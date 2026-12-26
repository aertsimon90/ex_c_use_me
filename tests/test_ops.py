import unittest
from array import array

import ex_c_use_me as c


class OpsTests(unittest.TestCase):
    def test_scalar(self):
        self.assertEqual(c.add(2**100, 1), 2**100 + 1)
        self.assertEqual(c.div(7.0, 2.0), 3.5)
        self.assertEqual(c.sqrt(16), 4.0)
        with self.assertRaises(ZeroDivisionError):
            c.div(1.0, 0.0)
        with self.assertRaises(ValueError):
            c.sqrt(-1)

    def test_arrays(self):
        x, y = array("d", [3, 6]), array("d", [4, 8])
        self.assertEqual(list(c.vhypot(x, y)), [5, 10])
        self.assertEqual(c.dot(x, y), 60)
        self.assertEqual(list(c.polyval(array("d", [2, 3, 5]), x)), [32, 95])
        self.assertEqual(len(c.vadd(array("d"), array("d"))), 0)
        with self.assertRaises(ValueError):
            c.vadd(x, array("d", [1]))
        with self.assertRaises(TypeError):
            c.vadd([1.0], [2.0])
