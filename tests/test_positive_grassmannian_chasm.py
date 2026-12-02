from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import verify_positive_grassmannian_chasm as v


def test_ast_zero_float_clean():
    audit = v.audit_zero_float_ast(Path(v.__file__).resolve())
    assert audit["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert audit["float_literals"] == 0
    assert audit["float_calls"] == 0
    assert audit["forbidden_imports"] == []


def test_interlacing_positive_plucker_identity():
    res = v.verify_interlacing_positive_plucker_identity()
    assert res["total_interlacing_identities_verified"] == 520
    assert res["grassmannians"]["Gr(5,10)"]["max_arc_count_r"] == 5


def test_icosahedron_gr36_chasm():
    res = v.verify_icosahedron_gr36_chasm()
    assert res["total_minors"] == 20
    assert res["count_abs_2phi"] == 10
    assert res["count_abs_2phi_sq"] == 10


def test_exact_rho_and_trilogarithmic_scaling():
    res = v.verify_exact_rho_and_scaling_laws()
    lam2 = res["trilogarithmic_exponents"]["2"]["decimal_bracket_8"]
    assert lam2[0] >= "0.21313900" and lam2[1] <= "0.21314000"
    bw = res["balan_wang_positive_base_bracket_8"]
    assert bw[0] >= "0.80804000" and bw[1] <= "0.80805000"
    bartlett = res["bartlett_real_base_bracket_8"]
    assert bartlett[0] >= "0.15163200" and bartlett[1] <= "0.15163400"


def test_deterministic_certificate_generation(tmp_path):
    out1 = tmp_path / "c1.json"
    out2 = tmp_path / "c2.json"
    r1 = v.run_all_verifications(out1)
    r2 = v.run_all_verifications(out2)
    assert r1["master_sha256"] == r2["master_sha256"]
    assert out1.read_text(encoding="utf-8") == out2.read_text(encoding="utf-8")
