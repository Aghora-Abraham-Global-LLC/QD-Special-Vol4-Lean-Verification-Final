import Lean
import QdVol4Core

namespace QuantumDilatonVol4.Audit
open QuantumDilatonVol4.LindbladPurity
open QuantumDilatonVol4.WernerBellChsh
open QuantumDilatonVol4.CayleyRmtKrylov

theorem qd_vol4_master_certificate :
    (∀ a d bx by_ S : Int, a + d = S → bx * bx + by_ * by_ ≤ a * d →
      S * S ≤ 2 * (a * a + d * d + 2 * (bx * bx + by_ * by_)) ∧
      a * a + d * d + 2 * (bx * bx + by_ * by_) ≤ S * S) ∧
    (∀ S p d : Int, p ≤ S → d ≤ p → max0 ((S - p) * d - p * (S - p)) = 0) ∧
    (∀ c45 R : Int, 2 * (c45 * c45) = R * R →
      let e0_22 := -(R * c45 + 0 * c45); let e0_67 := -(R * (-c45) + 0 * c45)
      let e45_22 := -(0 * c45 + R * c45); let e45_67 := -(0 * (-c45) + R * c45)
      let S_num := e0_22 - e0_67 + e45_22 + e45_67
      S_num * S_num = 8 * (R * R) * (R * R)) ∧
    (∀ n : Nat, ∀ u v : Nat → GaussInt4,
      innerRe n u v * innerRe n u v + innerIm n u v * innerIm n u v ≤
        vecNormSq n u * vecNormSq n v) ∧
    (∀ n : Nat, ∀ H L rho : Nat → Nat → GaussInt4,
      let Ldag : Nat → Nat → GaussInt4 := fun i j => g4Conj (L j i)
      let L2 := matMulG4 n Ldag L
      (matTraceMulRe n H rho - matTraceMulRe n rho H = 0 ∧
       matTraceMulIm n H rho - matTraceMulIm n rho H = 0) ∧
      (2 * matTraceMulRe n L (matMulG4 n rho Ldag) - matTraceMulRe n L2 rho - matTraceMulRe n rho L2 = 0 ∧
       2 * matTraceMulIm n L (matMulG4 n rho Ldag) - matTraceMulIm n L2 rho - matTraceMulIm n rho L2 = 0)) ∧
    (∀ D x : Int, 0 < D → 0 ≤ x → 0 ≤ D * x ∧ 2 * (D * x) < D * (D + 2 * x)) := by
  refine ⟨single_qubit_purity_bounds_2x2, xstate_esd_vanishes_when_d_le_p, optical_chsh_tsirelson_exact,
          robertson_heisenberg_cauchy_schwarz_any_dim, gksl_trace_preserving_any_dim,
          krylov_mss_saturation_strict_lt_half_dim⟩
end QuantumDilatonVol4.Audit

open Lean

def isQdVol4Decl (n : Name) : Bool :=
  match n.components with
  | `QuantumDilatonVol4 :: _ =>
    let s := n.toString
    !(n.isInternalDetail) && !(s.endsWith ".mk.inj") && !(s.endsWith ".mk.injEq") && !(s.endsWith ".mk.sizeOf_spec")
  | _ => false

def main (args : List String) : IO UInt32 := do
  let outPath := args.headD "generated/proof-manifest.json"
  IO.FS.createDirAll "generated"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `QdVol4Core }, { module := `QdVol4Audit }] {} (trustLevel := 1024)
  let ctx : Core.Context := { fileName := "<qd-vol4-audit>", fileMap := default }
  let st : Core.State := { env := env }
  let mut entries : Array (String × Json) := #[]
  let mut sorryCount : Nat := 0; let mut kernelOnlyCount : Nat := 0
  let mut satCertCount : Nat := 0; let mut thmCount : Nat := 0
  for (name, cinfo) in env.constants.toList do
    if isQdVol4Decl name then
      if let ConstantInfo.thmInfo _ := cinfo then
        thmCount := thmCount + 1
        let (axioms, _) ← Core.CoreM.toIO (Lean.collectAxioms name) ctx st
        let ax : Array String := axioms.map (·.toString)
        let hasSorry := ax.contains "sorryAx"
        let usesSat := ax.contains "Lean.ofReduceBool" || ax.contains "Lean.trustCompiler"
        if hasSorry then sorryCount := sorryCount + 1
        else if usesSat then satCertCount := satCertCount + 1
        else kernelOnlyCount := kernelOnlyCount + 1
        let tier := if hasSorry then "SORRY_FAIL" else if usesSat then "SAT_LRAT_CERT" else "KERNEL_ONLY"
        entries := entries.push (name.toString, Json.mkObj [("name", Json.str name.toString), ("tier", Json.str tier), ("axioms", Json.arr (ax.map Json.str)), ("sorryFree", Json.bool (!hasSorry))])
  let sorted := (entries.qsort (fun a b => a.1 < b.1)).map (·.2)
  let manifest := Json.mkObj [
    ("archive", Json.str "QD-Special-Vol4-Lean-Verification"),
    ("toolchain", Json.str Lean.versionString),
    ("mathlib_free", Json.bool true),
    ("preprint_doi", Json.str "10.5281/zenodo.24775584"),
    ("software_doi", Json.str "10.5281/zenodo.24780013"),
    ("theoremCount", Json.num thmCount),
    ("kernelOnlyCount", Json.num kernelOnlyCount),
    ("satCertCount", Json.num satCertCount),
    ("sorryCount", Json.num sorryCount),
    ("status", Json.str (if sorryCount == 0 && thmCount > 0 then "PASS" else "FAILED_SORRY")),
    ("theorems", Json.arr sorted)
  ]
  IO.FS.writeFile outPath (manifest.pretty ++ "\n")
  IO.println s!"[QD-VOL4-AUDIT] Theorems: {thmCount} | KernelOnly: {kernelOnlyCount} | SatCert: {satCertCount} | Sorry: {sorryCount} | Wrote: {outPath}"
  return if sorryCount == 0 && thmCount > 0 then 0 else 1
