import unittest

from ex_c_use_me import custom, evalc, execc


class WidthTests(unittest.TestCase):
    def test_fixed_widths(self):
        for bits in (64, 128, 256, 512, 1024, 2048, 4096, 8192):
            top = (1 << (bits - 1)) - 1
            self.assertEqual(evalc("x", {"x": top}, bits=bits), top)
            self.assertEqual(evalc("x", {"x": -top - 1}, bits=bits), -top - 1)
            with self.assertRaises(OverflowError):
                evalc("x + 1", {"x": top}, bits=bits)

    def test_auto_grows(self):
        self.assertEqual(evalc("1 << 5000"), 1 << 5000)
        self.assertEqual(evalc("x * x", {"x": 3**1500}), 3**3000)
        self.assertEqual(evalc("170141183460469231731687303715884105728 + 1"), 2**127 + 1)
        self.assertEqual(evalc("-1 >> 200"), -1)
        self.assertEqual(execc("int r = 1; for (int i=0;i<300;i++) r *= 2; return r;"), 2**300)
        f = custom("x * x * x", ["x"])
        self.assertEqual([f(2), f(2**900), f(3)], [8, 2**2700, 27])
        with self.assertRaises(OverflowError):
            evalc("1 << 9000")
        with self.assertRaises(ValueError):
            evalc("1", bits=100)
