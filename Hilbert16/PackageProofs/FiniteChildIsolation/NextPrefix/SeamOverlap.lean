import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CentralGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CentralGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CentralPieceOverlap
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.GluedPieceValues
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.PieceValues
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamGlue
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootPacket
/-!
# Agreement of the original lateral glued values and rates

On the overlap both literal gluings reduce to their actual central pieces.
Off its raw domain a piece's jet is unconstrained, so the central pieces are
completed there by the common first-band value. Their common root lifts and
prescribed logarithms then give exact agreement on the whole overlap.
Source: 03-separation.tex:114–120,270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}

open Classical in
/-- A formula evaluation is unconstrained off its domain; this one keeps the given evaluation on
its domain and uses the given function elsewhere. -/
def completedEvaluation {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}
    (V : FormulaEvaluation E f D) (g : ℂ → ℂ) : FormulaEvaluation E f D where
  atom_domains := V.atom_domains
  jet := fun word z => if z ∈ D then V.jet word z else g z
  local_formula := fun z hz => by
    obtain ⟨W, v, hW, hzW, hreps, hreg, hjet⟩ := V.local_formula z hz
    exact ⟨W, v, hW, hzW, hreps, hreg, fun word => by
      show (if z ∈ D then V.jet word z else g z) = _
      rw [if_pos hz]
      exact hjet word⟩

open Classical in
theorem completedEvaluation_jet_of_mem {E : PacketEvaluation C T} {f : PacketFormula C}
    {D : Set ℂ} (V : FormulaEvaluation E f D) (g : ℂ → ℂ) {z : ℂ} (hz : z ∈ D)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (completedEvaluation V g).jet word z = V.jet word z := by
  show (if z ∈ D then V.jet word z else g z) = _
  rw [if_pos hz]

open Classical in
theorem completedEvaluation_jet_of_not_mem {E : PacketEvaluation C T} {f : PacketFormula C}
    {D : Set ℂ} (V : FormulaEvaluation E f D) (g : ℂ → ℂ) {z : ℂ} (hz : z ∉ D)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (completedEvaluation V g).jet word z = g z := by
  show (if z ∈ D then V.jet word z else g z) = _
  rw [if_neg hz]

/-- The coupling factor of the first band. Source: 03-separation.tex:270–277. -/
def rootCouplingFactor (C : PacketCore Tag F n b) (T : PacketTest F n b R) (sign : Bool)
    (p : Fin m) (ell : Space m) (z : ℂ) : ℂ :=
  Complex.exp (∑ l : Fin m, (((if C.firstBand ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
    (T.geometry.determination sign C.firstBand).scale l z)

/-- The pieces completed off their raw domains by the common first-band value times their own
coupling factor. On each piece domain they are the given pieces.
Source: 03-separation.tex:114–120,270–294. -/
def rootAlignedPieces (E : PacketEvaluation C T) (ell : Space m)
    (piece : ∀ sign (j : Fin m), j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    ∀ sign (j : Fin m), j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :=
  fun sign j hj => completedEvaluation (piece sign j hj)
    (fun z => Hilbert16.RootTargets.rootValue E z * rootCouplingFactor C T sign p ell z)

/-- On its whole room the completed first-band piece is the common first-band value times the
coupling factor. Source: 03-separation.tex:114–120,270–277; 04-calculus.tex:90–100. -/
theorem rootAlignedPieces_root_jet (E : PacketEvaluation C T) (ell : Space m)
    (piece : ∀ sign (j : Fin m), j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (sign : Bool) (hroot : C.firstBand ≤ p) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign C.firstBand).domain) :
    (rootAlignedPieces E ell piece sign C.firstBand hroot).jet [] z =
      Hilbert16.RootTargets.rootValue E z * rootCouplingFactor C T sign p ell z := by
  have hlabel : (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m) =
      PacketLabel.root m := Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero ell
  by_cases hD : z ∈ (T.geometry.room sign C.firstBand).domain ∩
      E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩
  · have hjet : (rootAlignedPieces E ell piece sign C.firstBand hroot).jet [] z =
        (piece sign C.firstBand hroot).jet [] z :=
      completedEvaluation_jet_of_mem (piece sign C.firstBand hroot)
        (fun w => Hilbert16.RootTargets.rootValue E w * rootCouplingFactor C T sign p ell w) hD []
    rw [hjet, coupled_formula_jet_nil E sign C.firstBand p ell (piece sign C.firstBand hroot)
        inter_subset_left hD]
    have hzD := hD.2
    rw [hlabel] at hzD ⊢
    rw [Hilbert16.RootTargets.rootValue_eq E hzD]
    rfl
  · exact completedEvaluation_jet_of_not_mem (piece sign C.firstBand hroot)
      (fun w => Hilbert16.RootTargets.rootValue E w * rootCouplingFactor C T sign p ell w) hD []

section
variable
    (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1)

include left right

/-- On the overlap both literal gluings of the root-aligned pieces are the common first-band
value times one coupling factor. Source: 03-separation.tex:114–120,270–294. -/
theorem seamGlue_value_overlap (E : PacketEvaluation C T) (ell : Space m)
    (piece : ∀ sign (j : Fin m), j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    Set.EqOn (seamGlue rule true (bandPieceJets (rootAlignedPieces E ell piece true)))
      (seamGlue rule false (bandPieceJets (rootAlignedPieces E ell piece false)))
      (coupledDomain T.geometry true p ∩ coupledDomain T.geometry false p) := by
  intro z hz
  obtain ⟨hT, hF, hzT, hzF⟩ := both_signedHeights_le_good (C := C) hz
  have hroot_le : C.firstBand ≤ p := by
    change C.firstBand.val ≤ p.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  rw [seamGlue_of_height_le_good (C := C) rule left right true _ hz.1 hT,
    seamGlue_of_height_le_good (C := C) rule left right false _ hz.2 hF]
  unfold bandPieceJets
  rw [dite_eq_left hroot_le, dite_eq_left hroot_le,
    rootAlignedPieces_root_jet E ell piece true hroot_le hzT,
    rootAlignedPieces_root_jet E ell piece false hroot_le hzF]
  have hscale : ∀ l, (T.geometry.determination true C.firstBand).scale l z =
      (T.geometry.determination false C.firstBand).scale l z :=
    fun l => congrArg Complex.exp (Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.root_logarithms_eq E hzT hzF l)
  simp only [rootCouplingFactor, hscale]

theorem seamGlue_rate_overlap (E : PacketEvaluation C T) (l : Fin m) :
    Set.EqOn (seamGlue rule true (fun j => (T.geometry.determination true j).scale l))
      (seamGlue rule false (fun j => (T.geometry.determination false j).scale l))
      (coupledDomain T.geometry true p ∩ coupledDomain T.geometry false p) := by
  intro z hz
  obtain ⟨hT, hF, hzT, hzF⟩ := both_signedHeights_le_good (C := C) hz
  rw [seamGlue_of_height_le_good (C := C) rule left right true _ hz.1 hT,
    seamGlue_of_height_le_good (C := C) rule left right false _ hz.2 hF]
  exact congrArg Complex.exp (Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.root_logarithms_eq E hzT hzF l)

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
