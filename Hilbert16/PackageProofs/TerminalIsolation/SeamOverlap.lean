import Hilbert16.Blueprint.Controls
import Hilbert16.PackageProofs.WeightedMaximum.NamedPieces
import Hilbert16.PackageProofs.TerminalIsolation.PieceValues
import Hilbert16.PackageProofs.TerminalIsolation.CentralGeometry
import Hilbert16.Separation.RootLogarithms
/-!
# Agreement of the original lateral glued values and rates

On the overlap both literal gluings reduce to their actual central pieces.
Off its raw domain a piece's jet is unconstrained, so the central pieces are
completed there by the common first-band value. Their common root lifts and
prescribed logarithms then give exact agreement on the whole overlap.
Source: 03-separation.tex:114–120,270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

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

end

end Hilbert16.PackageProofs.TerminalIsolation
