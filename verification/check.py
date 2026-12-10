"""Validate the CβE source distribution without building Lean."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test

if not __debug__:
    raise SystemExit('Run Python without optimization.')
ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def load(name):
    return json.loads((ROOT / name).read_text())

def validate():
    self_test()
    inventory = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT / name
        assert path.resolve().is_relative_to(ROOT) and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        inventory[name] = digest
    actual = {str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file()
              and not any(x in {'.git', '.lake', '__pycache__'} for x in p.relative_to(ROOT).parts)}
    assert actual == set(inventory) | {'verification/files.sha256'}, actual ^ set(inventory)
    assert not (ROOT / '.github').exists()
    lean = load('verification/lean-sources.json')
    assert set(lean) == {n for n in actual if n.endswith('.lean')}
    holes = []
    for name, contract in lean.items():
        text = (ROOT / name).read_text()
        assert token_hash(text) == contract['executable_token_sha256'], name
        for kind, word in spans(text):
            if kind == 'identifier' and word in {'sorry', 'sorryAx', 'admit', 'axiom'}:
                holes.append((name, word))
    assert holes == [('comparators/Challenge.lean', 'sorry')] * 17, holes
    sources = load('verification/source.json')
    lock = load('lake-manifest.json')
    assert not sources['local_packages']
    assert sources['lean'] == (ROOT / 'lean-toolchain').read_text().strip()
    assert sources['external_packages'] == [
        {k: p[k] for k in ['name', 'url', 'rev']} for p in lock['packages']]
    for p in lock['packages']:
        assert p['type'] == 'git' and re.fullmatch('[0-9a-f]{40}', p['rev'])
        assert p['url'].split('/')[3] in {'leanprover', 'leanprover-community'}
    config = tomllib.loads((ROOT / 'lakefile.toml').read_text())
    assert config['defaultTargets'] == ['CBetaE']
    assert all(p['git'].split('/')[3] in {'leanprover', 'leanprover-community'} for p in config['require'])
    modules = {str(Path(n).with_suffix('')).replace('/', '.') for n in lean if n.startswith('CBetaE')}
    modules |= {'Challenge', 'Solution', 'ComparatorDefinitions'}
    for n in lean:
        code = ''.join(text if kind != 'comment' else ' ' for kind, text in spans((ROOT/n).read_text()))
        for imp in re.findall(r'^(?:public )?import (\S+)', code, re.M):
            assert imp in modules or imp.split('.')[0] in {'Mathlib', 'Lean', 'Init'}, (n, imp)
    ledger = load('verification/statements.json')['statements']
    expected = [s['declaration'] for s in ledger]
    assert len(expected) == len(set(expected)) == 17
    for name in ['comparator.json', 'comparator-nanoda.json']:
        cfg = load('comparators/' + name)
        assert cfg['theorem_names'] == expected
        assert cfg['challenge_module'] == 'Challenge' and cfg['solution_module'] == 'Solution'
        assert not cfg['definition_names'] and set(cfg['permitted_axioms']) == ALLOWED
    for module in ['Challenge', 'Solution']:
        text = (ROOT / f'comparators/{module}.lean').read_text()
        signatures = re.findall(r'^theorem[\s\S]*? := by$', text, re.M)
        assert len(signatures) == 17
        for signature, statement in zip(signatures, ledger):
            assert token_hash(signature.rsplit(':= by', 1)[0].rstrip()) == statement['signature_token_sha256']
    for path in ROOT.rglob('*.md'):
        if any(x in {'.lake', '.git'} for x in path.relative_to(ROOT).parts):
            continue
        for link in re.findall(r'\]\(([^)]+)\)', path.read_text()):
            if link.startswith(('http:', 'https:', '#')):
                continue
            assert (path.parent / link.split('#')[0]).exists(), (path, link)
    print(f'PASS: {len(actual)} files, {len(lean)} Lean contracts, 17 challenge signatures, public dependency and import closure, and documentation links.')

def axiom_log(path):
    text = Path(path).read_text()
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S)
    found = set(re.findall(r"'([^']+)' does not depend on any axioms", text))
    for name, raw in reports:
        assert {p.strip() for p in raw.split(',') if p.strip()} <= ALLOWED, name
        found.add(name)
    needed = {'CBetaE.matsumoto_identity', 'CBetaE.Continuous.theorem_1_1_unconditional',
              'CBetaE.Continuous.proposition_1_2_unconditional', 'CBetaE.Continuous.proposition_1_3',
              'CBetaE.proposition_2_4_unconditional', 'CBetaE.proposition_2_8_unconditional',
              'CBetaE.Continuous.lemma_3_5', 'CBetaE.Continuous.lemma_3_6', 'CBetaE.Continuous.lemma_3_7'}
    assert needed <= found, needed - found
    assert not re.search(r'error(?:\([^\n]*\))?:|sorryAx', text)
    print('PASS: main production axiom closures.')

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    args = parser.parse_args()
    validate()
    if args.axiom_log:
        axiom_log(args.axiom_log)
