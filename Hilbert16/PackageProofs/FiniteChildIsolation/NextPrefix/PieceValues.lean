import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.AnalyticInputs
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceSmooth
/-!
# Values of coupled pieces from their actual lifted atoms

The empty jet is the actual raw value times its displayed exponential
normalization. Local representatives also supply its real differentiability.
Source: 03-separation.tex:174–205,270–294,379–411; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def coupledFactor {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (sign : Bool) (j p : Fin m) (ell : Space m) : ℂ → ℂ :=
  fun z => Complex.exp (∑ l : Fin m,
    (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
      (T.geometry.determination sign j).scale l z)

theorem lifted_jet_nil_of_representative {Tag : Type} {s : ℕ}
    {g : LiftedFunction Tag s} {D : Set ℂ} {input : ℂ → ComplexSpace s}
    (V : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D)
    (r : g.Representative) (hr : input z ∈ g.domain r) (hlift : g.tag r = V.lift) :
    V.jet [] z = g.value r (input z) := by
  obtain ⟨W, r', hW, hzW, htag, hlocal⟩ := V.locally_represented z hz
  have hjet := (hlocal z ⟨hzW, hz⟩).2 []
  have hoverlap := g.overlap r' r (htag.trans hlift.symm) ⟨(hlocal z ⟨hzW, hz⟩).1, hr⟩
  simpa only [complexIndependentJet] using hjet.trans (hoverlap)

theorem coupled_formula_jet_nil {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (evaluation : PacketEvaluation C T) (sign : Bool) (j p : Fin m) (ell : Space m)
    {D : Set ℂ} (V : FormulaEvaluation evaluation (coupledFormula sign j p ell) D)
    (hD : D ⊆ (T.geometry.room sign j).domain) {z : ℂ} (hz : z ∈ D) :
    V.jet [] z = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
      Complex.exp (∑ l : Fin m,
        (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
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
        (lifted_jet_nil_of_representative (rawAtom.evaluation evaluation)
          (V.atom_domains rawAtom hraw hz) r_raw (hdomain_raw hW) htag_raw).symm
      _ = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z := rfl
  have hlog_val : ∀ l : Fin m,
      Complex.exp (v (.logarithm sign j l) (T.input z)) =
        (T.geometry.determination sign j).scale l z := by
    intro l
    let logAtom : PacketAtom C := .logarithm sign j l
    have hlog : logAtom ∈ (coupledFormula sign j p ell).atoms := by
      rw [Hilbert16.PackageProofs.FiniteChildIsolation.coupledFormula_atoms]
      simp only [List.mem_cons, List.mem_flatten, List.mem_ofFn]
      exact Or.inr ⟨[PacketAtom.logarithm sign j l], ⟨l, rfl⟩, by simp [logAtom]⟩
    obtain ⟨r_log, htag_log, hdomain_log, heq_log⟩ := hreps logAtom hlog
    have hrep_val : logAtom.function.value r_log (T.input z) =
        (evaluation.logarithm sign j l).jet [] z :=
      lifted_jet_nil_of_representative (logAtom.evaluation evaluation)
        (V.atom_domains logAtom hlog hz) r_log (hdomain_log hW) htag_log |>.symm
    have hlog_value : v (.logarithm sign j l) (T.input z) =
        (T.geometry.determination sign j).logarithm l z := by
      rw [heq_log hW, hrep_val, evaluation.logarithm_identity sign j l z (hD hz)]
    rw [hlog_value]
    rfl
  let ν : Space m := fun l => if j ≤ l ∧ l < p then ell l else 0
  have hnorm : (PacketFormula.normalization sign j ν).eval v (T.input z) =
      Complex.exp (∑ l : Fin m, (ν l : ℂ) *
        (T.geometry.determination sign j).scale l z) := by
    rw [Hilbert16.PackageProofs.FiniteChildIsolation.normalization_eval]
    exact congrArg Complex.exp (Finset.sum_congr rfl fun l _ => by rw [hlog_val l])
  calc
    V.jet [] z = (coupledFormula sign j p ell).eval v (T.input z) := hjet []
    _ = v rawAtom (T.input z) * (PacketFormula.normalization sign j ν).eval v (T.input z) := rfl
    _ = _ := by
      rw [hraw_val, hnorm]

theorem lifted_jet_nil_differentiableAt {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    (L : LiftedEvaluation g D T.input) (hDopen : IsOpen D) {z : ℂ}
    (hz : z ∈ D) (hord : z ∈ T.ordinary.domain) (hpath : z ∈ T.path.domain) :
    DifferentiableAt ℝ (L.jet []) z := by
  obtain ⟨W, r, hW, hzW, -, hlocal⟩ := L.locally_represented z hz
  have hpoint : T.input z ∈ g.domain r := (hlocal z ⟨hzW, hz⟩).1
  have hcomp : ContDiffAt ℝ 1 (fun w => g.value r (T.input w)) z :=
    (((g.smooth r).of_le (by simp)).contDiffAt ((g.domain_open r).mem_nhds hpoint)).comp z
      (packetInput_contDiffAt hord hpath)
  have hEq : L.jet [] =ᶠ[𝓝 z] (fun w => g.value r (T.input w)) := by
    filter_upwards [(hW.inter hDopen).mem_nhds ⟨hzW, hz⟩] with w hw
    simpa only [complexIndependentJet] using (hlocal w hw).2 []
  exact (hcomp.congr_of_eventuallyEq hEq).differentiableAt (by norm_num)


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
