"""Small synthetic files for the container's EEST runner."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest


def fixture():
    # An invalid empty transaction envelope has a known result and unchanged state.
    case = {"indexes": {"data": 0, "gas": 0, "value": 0}, "txbytes": "0x",
            "expectException": "TransactionException.INVALID_SIGNATURE_VRS",
            "hash": "0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421",
            "logs": "0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347"}
    return {"pre": {}, "post": {"Osaka": [case]},
            "env": {"currentCoinbase": 0, "currentTimestamp": 0, "currentNumber": 1,
                    "currentGasLimit": 100000},
            "transaction": {"to": "0x20", "sender": 1, "nonce": 0, "gasPrice": 1,
                            "value": [0], "data": ["0x"], "gasLimit": [21000]}}


class FixtureTest(unittest.TestCase):
    def check_file(self, doc, code):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder, "fixture.json")
            path.write_text(json.dumps(doc))
            result = subprocess.run([".lake/build/bin/guillotine-lean-eest", "--file", path],
                                    capture_output=True, text=True, timeout=20)
        self.assertEqual(result.returncode, code, result)
        return result

    def test_partial_file(self):
        good = fixture()
        self.check_file({"a": good}, 0)
        good["post"]["Amsterdam"] = [{}]
        for bad in ({}, {"post": {"Unknown": []}}, {**fixture(), "env": {}}):
            result = self.check_file({"a": good, "b": bad, "c": fixture()}, 1)
            self.assertIn("passed=2 failed=0 total=2 file_errors=1 beyond_osaka=1", result.stdout)

    def test_multiple_errors_count_as_one_file(self):
        mixed = fixture()
        mixed["post"]["Osaka"].append({})
        mixed["post"]["Unknown"] = []
        result = self.check_file({"a": mixed, "b": {}}, 1)
        self.assertIn("passed=1 failed=1 total=2 file_errors=1", result.stdout)

    def test_widths(self):
        acct = {"balance": 0, "nonce": 0, "code": "0x", "storage": {}}
        for pre, error in [({hex(1 << 160): acct}, "address exceeds 160 bits"),
                           ({"0": {**acct, "storage": {hex(1 << 256): 1}}}, "storage key exceeds 256 bits")]:
            result = self.check_file({"a": {**fixture(), "pre": pre}}, 1)
            self.assertIn(error, result.stderr)
            self.assertIn("file_errors=1", result.stdout)
