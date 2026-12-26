import re, subprocess, pathlib, tempfile

src = pathlib.Path('TrackFour.lean').read_text()
assert not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|extern|implemented_by)\b', src)
names = re.findall(r'^(?:noncomputable )?(?:def|theorem|lemma) (\w+)', src, re.M)
assert len(names) >= 18 and len(names) == len(set(names)), len(names)
with tempfile.TemporaryDirectory() as t:
    check = pathlib.Path(t, 'Audit.lean')
    check.write_text('import TrackFour\n' + ''.join('#print axioms TrackFour.' + n + '\n' for n in names))
    output = subprocess.check_output(['lake', 'env', 'lean', str(check)], text=True)
    print(output, end='')
    assert 'warning:' not in output.lower(), output
    for name in names:
        m = re.search(
            r"'TrackFour\." + name + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
            output,
        )
        assert m, name
        if m[1]:
            assert {x.strip() for x in m[1].split(',')} <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, m[1])
print('audit OK', len(names))
