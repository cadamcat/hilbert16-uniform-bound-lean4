import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlue
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstOverlapGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstSeamPins
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PieceValues
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootOverlap
import Hilbert16.Separation.RootLogarithms
/-!
# Agreement of the first actual lateral interpolations

On the coupled overlap both cutoffs vanish. The shared original root
lift and root logarithms then identify the normalized central pieces
and all glued rates exactly.
Source: 03-separation.tex:114–120,270–294.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The same normalized central formula has equal values on the two
original sides of the first coupled overlap. -/
theorem probe_first_piece_overlap (E : PacketEvaluation C T)
    (p : Fin m) (hp : p.val = 1) (hroot : C.firstBand ≤ p) (ell : Space m)
    (piece : ∀ sign (j : Fin m), j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
      (T.geometry.room sign j).domain)
    {z : ℂ} (hz : z ∈ coupledDomain T.geometry true p ∩ coupledDomain T.geometry false p) :
    (piece true C.firstBand hroot).jet [] z = (piece false C.firstBand hroot).jet [] z := by
  have hcentral := probe_first_overlap_central T.geometry C.firstBand p C.firstBand_zero hp hz
  have hlabel := Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero ell
  have hraw : ∀ sign, (T.geometry.room sign C.firstBand).domain ⊆ E.domain sign (PacketLabel.root m) := by
    intro sign v hv
    rw [← hlabel]
    exact (piece sign C.firstBand hroot).atom_domains
      (.raw sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)
      (by simp [coupledFormula, PacketFormula.atoms]) hv
  have hcoupled : ∀ sign, z ∈ coupledDomain T.geometry sign C.firstBand := by
    intro sign
    have hh := hcentral sign
    have ho := (T.geometry.room sign C.firstBand).ordered z.re hh.1.1
    have hc := (T.geometry.room sign C.firstBand).collar_positive z.re hh.1.1
    have hs := (T.geometry.room sign C.firstBand).side_positive z.re hh.1.1
    refine ⟨C.firstBand, le_rfl, hh.1, ?_⟩
    simp only [lt_self_iff_false, ite_false]
    linarith
  have hrawEq := Hilbert16.RootTargets.root_lateral_jet_eq E C.firstBand_zero hraw
    ⟨hcoupled true, hcoupled false⟩
  have hsum : (∑ l : Fin m, ((if C.firstBand ≤ l ∧ l < p then ell l else 0 : ℝ) : ℂ) *
      (T.geometry.determination true C.firstBand).scale l z) =
      ∑ l : Fin m, ((if C.firstBand ≤ l ∧ l < p then ell l else 0 : ℝ) : ℂ) *
        (T.geometry.determination false C.firstBand).scale l z := by
    apply Finset.sum_congr rfl
    intro l _
    rw [show (T.geometry.determination true C.firstBand).scale l z =
        (T.geometry.determination false C.firstBand).scale l z from
      congrArg Complex.exp (Hilbert16.Separation.root_logarithms_eq E
        (hcentral true).1 (hcentral false).1 l)]
  rw [probe_coupled_piece_zeroth E true C.firstBand p ell _ _ z
      (hcentral true).1 (hcentral true).1,
    probe_coupled_piece_zeroth E false C.firstBand p ell _ _ z
      (hcentral false).1 (hcentral false).1, hlabel, hrawEq, hsum]

/-- The literal first-child glued values agree on the full lateral overlap. -/
theorem probe_first_glue_value_overlap (E : PacketEvaluation C T)
    (p : Fin m) (hp : p.val = 1) (hroot : C.firstBand ≤ p) (ell : Space m)
    (piece : ∀ sign (j : Fin m), j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (aligned : ∀ z ∈ coupledDomain T.geometry true p ∩ coupledDomain T.geometry false p,
      (piece true C.firstBand hroot).jet [] z = (piece false C.firstBand hroot).jet [] z)
    (w : Bool → ℝ → ℝ)
    (hpos : ∀ sign u, (T.geometry.room sign C.firstBand).start < u → 0 < w sign u)
    {z : ℂ} (hz : z ∈ coupledDomain T.geometry true p ∩ coupledDomain T.geometry false p) :
    probeFirstGlue (T.geometry.room true C.firstBand) (w true)
      ((piece true C.firstBand hroot).jet []) ((piece true p le_rfl).jet []) z =
    probeFirstGlue (T.geometry.room false C.firstBand) (w false)
      ((piece false C.firstBand hroot).jet []) ((piece false p le_rfl).jet []) z := by
  have hcentral := probe_first_overlap_central T.geometry C.firstBand p C.firstBand_zero hp hz
  have ht := probeFirstCutoff_zero _ (w true) (hpos true) (hcentral true).1.1 (hcentral true).2.le
  have hf := probeFirstCutoff_zero _ (w false) (hpos false) (hcentral false).1.1 (hcentral false).2.le
  simp only [probeFirstGlue, ht, hf, sub_zero, one_mul, zero_mul, add_zero]
  exact aligned z hz

/-- Every literal first-child glued rate agrees on the full lateral overlap. -/
theorem probe_first_glue_rate_overlap (E : PacketEvaluation C T)
    (p : Fin m) (hp : p.val = 1) (w : Bool → ℝ → ℝ)
    (hpos : ∀ sign u, (T.geometry.room sign C.firstBand).start < u → 0 < w sign u)
    (l : Fin m) {z : ℂ}
    (hz : z ∈ coupledDomain T.geometry true p ∩ coupledDomain T.geometry false p) :
    probeFirstGlue (T.geometry.room true C.firstBand) (w true)
      ((T.geometry.determination true C.firstBand).scale l)
      ((T.geometry.determination true p).scale l) z =
    probeFirstGlue (T.geometry.room false C.firstBand) (w false)
      ((T.geometry.determination false C.firstBand).scale l)
      ((T.geometry.determination false p).scale l) z := by
  have hcentral := probe_first_overlap_central T.geometry C.firstBand p C.firstBand_zero hp hz
  have ht := probeFirstCutoff_zero _ (w true) (hpos true) (hcentral true).1.1 (hcentral true).2.le
  have hf := probeFirstCutoff_zero _ (w false) (hpos false) (hcentral false).1.1 (hcentral false).2.le
  simp only [probeFirstGlue, ht, hf, sub_zero, one_mul, zero_mul, add_zero]
  exact congrArg Complex.exp
    (Hilbert16.Separation.root_logarithms_eq E (hcentral true).1 (hcentral false).1 l)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
