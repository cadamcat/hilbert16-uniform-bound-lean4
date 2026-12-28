import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.Separation.Pending.RootCoupledGrowth
/-!
The value of a coupled band formula: the raw packet of the band times the
exponential of its selected later normalization, evaluated at the band's
own determination. Source: 03-separation.tex:270–277.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/- Proof sketch. As in `rootGrowth_outer_formula_jet_nil`: take the local
formula of `V` at `z`, `V.jet [] z = (coupledFormula sign j p ell).eval v (T.input z)`.
The formula is `raw * normalization`; the raw atom is handled exactly as there.
Unfold `PacketFormula.normalization` with `rootGrowth_formula_eval_sum`,
`List.map_ofFn`, `List.sum_ofFn`; each `logarithm sign j l` atom evaluates, by
its representative and `rootGrowth_jet_nil_of_representative`, to
`(evaluation.logarithm sign j l).jet [] z`, which is
`(T.geometry.determination sign j).logarithm l z` by `logarithm_identity`
(using `hD hz`). Finally `BandDetermination.scale` is `exp ∘ logarithm`. -/
private theorem formula_sum_atoms (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

private theorem normalization_atoms (sign : Bool) (j : Fin m) (ν : Space m) (a : PacketAtom C) :
    a ∈ (PacketFormula.normalization sign j ν).atoms ↔
      ∃ i, a = .logarithm sign j i := by
  simp [PacketFormula.normalization, PacketFormula.atoms, formula_sum_atoms, eq_comm]

private theorem formula_normalization_eval (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).eval v x =
      Complex.exp (∑ i : Fin m, (ν i : ℂ) * Complex.exp (v (.logarithm sign j i) x)) := by
  simp [PacketFormula.normalization, PacketFormula.eval, rootGrowth_formula_eval_sum,
    List.map_ofFn, List.sum_ofFn]

/-- The value of a coupled band formula. -/
theorem coupled_formula_jet_nil {T : PacketTest F n b R}
    (evaluation : PacketEvaluation C T) (sign : Bool) (j p : Fin m) (ell : Space m)
    {D : Set ℂ} (V : FormulaEvaluation evaluation (coupledFormula sign j p ell) D)
    (hD : D ⊆ (T.geometry.room sign j).domain) {z : ℂ} (hz : z ∈ D) :
    V.jet [] z = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
      Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
        (T.geometry.determination sign j).scale l z) := by
  let rawAtom : PacketAtom C := .raw sign ⟨j.castSucc, prefixCoefficients ell j⟩
  have hraw : rawAtom ∈ (coupledFormula sign j p ell).atoms := by
    simp [rawAtom, coupledFormula, PacketFormula.atoms]
  obtain ⟨W, v, _, hW, hreps, _, hjet⟩ := V.local_formula z hz
  obtain ⟨r_raw, htag_raw, hdomain_raw, heq_raw⟩ := hreps rawAtom hraw
  have hraw_val : v rawAtom (T.input z) =
      (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z := by
    calc
      v rawAtom (T.input z) = rawAtom.function.value r_raw (T.input z) := heq_raw hW
      _ = (rawAtom.evaluation evaluation).jet [] z :=
        (rootGrowth_jet_nil_of_representative (rawAtom.evaluation evaluation)
          (V.atom_domains rawAtom hraw hz) r_raw (hdomain_raw hW) htag_raw).symm
      _ = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z := rfl
  have hlog_val : ∀ l : Fin m, Complex.exp (v (.logarithm sign j l) (T.input z)) =
      (T.geometry.determination sign j).scale l z := by
    intro l
    let logAtom : PacketAtom C := .logarithm sign j l
    have hlog : logAtom ∈ (coupledFormula sign j p ell).atoms := by
      simp only [coupledFormula, PacketFormula.atoms, List.mem_append, normalization_atoms]
      right
      exact ⟨l, rfl⟩
    obtain ⟨r_log, htag_log, hdomain_log, heq_log⟩ := hreps logAtom hlog
    have hrep_val : logAtom.function.value r_log (T.input z) =
        (evaluation.logarithm sign j l).jet [] z := by
      have hdom : z ∈ logAtom.domain evaluation := V.atom_domains logAtom hlog hz
      exact (rootGrowth_jet_nil_of_representative (logAtom.evaluation evaluation)
        hdom r_log (hdomain_log hW) htag_log).symm
    have hz_room : z ∈ (T.geometry.room sign j).domain := hD hz
    have heval : v (.logarithm sign j l) (T.input z) =
        (T.geometry.determination sign j).logarithm l z := by
      rw [heq_log hW, hrep_val, evaluation.logarithm_identity sign j l z hz_room]
    rw [heval]
    rfl
  let ν : Space m := fun l => if j ≤ l ∧ l < p then ell l else 0
  have hnorm : (PacketFormula.normalization sign j ν).eval v (T.input z) =
      Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
        (T.geometry.determination sign j).scale l z) := by
    rw [formula_normalization_eval]
    refine congrArg Complex.exp (Finset.sum_congr rfl fun l _ => ?_)
    rw [hlog_val l]
  calc
    V.jet [] z = (coupledFormula sign j p ell).eval v (T.input z) := hjet []
    _ = v rawAtom (T.input z) * (PacketFormula.normalization sign j ν).eval v (T.input z) := rfl
    _ = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
        Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
          (T.geometry.determination sign j).scale l z) := by
      rw [hraw_val, hnorm]

end Hilbert16.Separation

