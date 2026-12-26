import unittest

from ex_c_use_me import CError, custom, evalc


class CustomTests(unittest.TestCase):
    def test_custom(self):
        f = custom("a*x + 1", ["x", "a"])
        self.assertEqual(f(3, 2), 7)
        self.assertEqual(f(1.5, 2), 4.0)
        g = custom("bigint r = 1; for (int i = 2; i <= n; i++) r *= i; return r;", ["n"])
        self.assertEqual([g(5), g(3), g(5)], [120, 6, 120])
        self.assertEqual(custom("2+3")(), 5)
        with self.assertRaises(TypeError):
            f(1)
        with self.assertRaises(CError):
            custom("y + 1", ["x"])


class BoundaryTests(unittest.TestCase):
    def test_64bit_edges(self):
        f = custom("x", ["x"])
        for base in (0, 2**31, 2**32, 2**63, 2**64):
            for v in (base - 1, base, base + 1):
                self.assertEqual(f(v), v)
                self.assertEqual(f(-v), -v)


class FastPathTests(unittest.TestCase):
    def test_matches_big_engine(self):
        import random
        rng = random.Random(2)
        values = [0, 1, -1, 7, 2**31, -2**31, 2**62, 2**63 - 1, -2**63, 2**80, 2.5, 0.0]
        for src in ("a+b", "a-b", "a*b", "a/b", "a%b", "-a", "a<b", "a==b",
                    "a&&b", "a ? a*a : b", "a*a*a + b"):
            f = custom(src, ["a", "b"])
            for _ in range(300):
                a, b = rng.choice(values), rng.choice(values)
                try:
                    want = evalc(src, {"a": a, "b": b})
                except Exception as e:
                    with self.assertRaises(type(e)):
                        f(a, b)
                else:
                    self.assertEqual(f(a, b), want, (src, a, b))


class ArrayModeTests(unittest.TestCase):
    def test_array(self):
        from array import array
        f = custom("sqrt(x*x + y*y) - k", ["x", "y", "k"])
        n = 1000
        x, y = array("d", [3] * n), array("d", [4] * n)
        self.assertEqual(list(f(x, y, 1)), [4.0] * n)
        with self.assertRaises(ValueError):
            f(x, array("d", [1]), 0)
        with self.assertRaises(CError):
            custom("x % 2", ["x"])(x)


class ChainTests(unittest.TestCase):
    def test_chain_matches_engine(self):
        import random
        rng = random.Random(3)
        sources = ("a*a*a + 2*a*b - b/3", "1/2 + a*b", "-a + sqrt(b*b) * (7/2)",
                   "a % 7 + b*3 - 1", "(a+b)*(a-b)/(a*a+1)", "log(a) + exp(b/100)",
                   "a*2.5 + b")
        for src in sources:
            f = custom(src, ["a", "b"])
            for i in range(400):
                if i % 2:
                    a, b = rng.uniform(-50, 50), rng.uniform(-50, 50)
                else:
                    a, b = (rng.choice([0, 3, -9, 2**40, 2**63 - 1]) for _ in "ab")
                try:
                    want = evalc(src, {"a": a, "b": b})
                except Exception as e:
                    with self.assertRaises(type(e)):
                        f(a, b)
                else:
                    got = f(a, b)
                    self.assertEqual(repr(got), repr(want), (src, a, b))
