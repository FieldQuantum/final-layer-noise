"""Source coverage, integrity and theorem-resolution checks for the paper."""
from __future__ import annotations

from collections import Counter
import unittest

import manuscript as m


class MapTests(unittest.TestCase):
    def setUp(self):
        self.sources = {"main": [r"\begin{theorem}", "claim", r"\end{theorem}"],
                        "SM": ["comment", r"% \begin{lemma}"]}
        self.head = "main\t1\t1\tcontext\tIntroduction\t-\tBegin theorem\n"
        self.body = "main\t2\t3\tchecked\tProof\tPaper.A.ok Paper.B.done\tClaim\n"
        self.tail = "SM\t1\t2\tcontext\tTitle\t-\tCommented claim\n"
        self.table = self.head + self.body + self.tail

    def test_inventory(self):
        rows, sources, claims = m.validate(m.read_inputs())
        self.assertEqual(sum(len(v) for v in sources.values()), 3910)
        self.assertEqual(Counter(s for s, *_ in claims), {"main": 4, "SM": 18})
        self.assertGreaterEqual(len(rows), 900)
        self.assertGreaterEqual(len(m.script(rows)[0]), 2500)
        self.assertFalse(any(r.status == "open" for r in rows))

    def test_primary_regression_coverage(self):
        from verify_paper import HEADLINE_THEOREMS
        primary = {n for *_, refs in m.ENVIRONMENTS for n in refs}
        self.assertFalse(primary - set(HEADLINE_THEOREMS))
        self.assertEqual(len(HEADLINE_THEOREMS), len(set(HEADLINE_THEOREMS)))

    def test_changed_pin(self):
        inputs = m.read_inputs()
        for name in m.INPUTS:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "changed"):
                m.validate({**inputs, name: inputs[name] + b" "})

    def test_contiguity(self):
        for tab in (self.body + self.tail, self.table[:-len(self.tail)],
                    self.head + self.head + self.body + self.tail,
                    self.tail + self.head + self.body,
                    self.table.replace("SM\t1\t2", "SM\t2\t2")):
            with self.subTest(tab=tab), self.assertRaisesRegex(ValueError, "coverage"):
                m.parse(tab, self.sources)

    def test_fields_and_refs(self):
        for text, replacement in (("checked", "untested"), ("Proof", " "),
                                  ("Paper.B.done", "Paper.A.ok"),
                                  ("Paper.B.done", "Mathlib.Example"),
                                  ("Paper.B.done", "Paper.A.unsafe#command"),
                                  ("Paper.A.ok Paper.B.done", "-"),
                                  ("SM\t1\t2", "SM\t2\t1"),
                                  ("main\t2\t3", "main\t2\t4"),
                                  ("Title", "bad\ttitle")):
            with self.subTest(replacement=replacement), self.assertRaises(ValueError):
                m.parse(self.table.replace(text, replacement), self.sources)

    def test_unmapped_statement(self):
        rows = m.parse(self.table, self.sources)
        self.assertEqual(m.stated(self.sources, rows), [("main", 1, 3, "theorem")])
        without = m.parse(self.table.replace("checked", "context"), self.sources)
        with self.assertRaisesRegex(ValueError, "unmapped"):
            m.stated(self.sources, without)
        self.sources["main"][2] = r"% \end{theorem}"
        with self.assertRaisesRegex(ValueError, "unmapped"):
            m.stated(self.sources, rows)

    def test_all_parts_of_statement_must_be_mapped(self):
        from dataclasses import replace
        rows, _, claims = m.validate(m.read_inputs())
        damaged = [replace(row, status="context") if row.source == "SM" and row.start == 131
                   else row for row in rows]
        with self.assertRaisesRegex(ValueError, "unmapped theorem lines"):
            m.anchors(damaged, claims)

    def test_negative_control_is_not_a_reference(self):
        for name, module in (("Paper.Hidden.ok", "Paper.VacuityAudit"),
                             ("Paper.VacuityAudit.ok", "Paper.Hidden")):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "negative control"):
                m.locations([name], f"{name} {module} 1 2\n")

    def test_resolution(self):
        names, script = m.script(m.parse(self.table, self.sources))
        self.assertEqual(names, ["Paper.A.ok", "Paper.B.done"])
        self.assertIn(".thmInfo", script)
        self.assertIn("findDeclarationRanges?", script)
        a, b = "Paper.A.ok Paper.A 1 3\n", "Paper.B.done Paper.B 1 2\n"
        self.assertEqual(m.locations(names, a+b)[names[0]], ["Paper.A", 1, 3])
        for output in (a, b+a, a+a+b, a+b.replace("Paper.B 1", "Mathlib.A 1"),
                       a+b.replace("1 2", "3 2"), a+b+"extra", a.replace("1 3", "0 3")+b):
            with self.subTest(output=output), self.assertRaises(ValueError):
                m.locations(names, output)


if __name__ == "__main__":
    unittest.main()
