"""Check exact successful reports and reject misleading output."""
import unittest

from verify_six_kernels import require_report


class CheckerReports(unittest.TestCase):
    def test_verified_checker_formats(self):
        for name in ("con-leche", "con-ron"):
            require_report(name, f"{name}: accepted 58544 declarations (--verified)")
            require_report(name, "accepted 58,544 declarations (--verified)")
        require_report("nanoda_bin", "Checked 59790 declarations with no typechecker errors.")
        require_report("nanoda_bin", "Checked 3491 declarations with no errors")

    def test_malformed_or_negative(self):
        for report in ("", "con-ron: accepted 1 declarations (--verified)",
                       "accepted 0 declarations (--verified)",
                       "accepted 2 declarations", "accepted 2,,3 declarations (--verified)",
                       "accepted 1 declarations (--verified)\nfailed"):
            with self.subTest(report=report), self.assertRaises(ValueError):
                require_report("con-leche", report)
        with self.assertRaises(ValueError):
            require_report("nanoda_bin", "Checked 2 declarations with 1 typechecker errors")
        with self.assertRaises(ValueError):
            require_report("nanoda_bin", "Checked 2 declarations with no typechecker errors, 1 pretty printer errors")


if __name__ == "__main__":
    unittest.main()
