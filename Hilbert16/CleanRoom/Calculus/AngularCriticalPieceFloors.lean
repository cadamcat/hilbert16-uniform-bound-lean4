import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCoupledSourceFloors
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularRectangleMeasuredCosts
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
/-! # The original source charges in a preceding upgrade

The two estimates for a preceding transition use joins and cutoffs
whose leading child is at or after the coupled band. At a fixed
coupling these terms come from the finitely many original prefix labels
and background terms, together with the selected seams.
Source: 03-separation.tex:521–700,959–1053,1335–1427.
-/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The join and later cutoff charges can use the same original-source floor. -/
def CriticalPieceMechanism (p : Fin m) {j : Fin m} (M : SourceMechanism C j) : Prop :=
  match M with
  | .join _ _ => True
  | .cutoff _ r _ _ _ _ _ =>
    ∃ child : Fin m, p ≤ child ∧ 0 < F.coefficient r child ∧
      ∀ l, l < child → F.coefficient r l = 0

/-- The physical floor on the zeroth jets of the prefix pieces. -/
def OriginalCriticalPieceFloor (B : DifferentiatedPacketBounds A E) (p : Fin m) (ell : Space m) (r : ℝ) : Prop :=
  ∀ (a : PacketSourceIndex B.toUniformPacketBounds), a.band ≤ p →
    (a.atom = .raw a.sign ⟨a.band.castSucc, prefixCoefficients ell a.band⟩ ∨
      ∃ l, a.atom = .background a.sign a.band l) →
    a.word = [] → a.direction = .path → CriticalPieceMechanism p a.term.mechanism →
    (∃ z, z ∈ a.active) → r ≤ a.term.precision * a.term.costLower

/-- The raw labels of the pieces are fixed by their coupled prefix. -/
noncomputable def criticalPieceLabels (p : Fin m) (ell : Space m) : Finset (Bool × PacketLabel m) := by
  classical
  exact ((Finset.univ : Finset Bool) ×ˢ (Finset.univ.filter fun j : Fin m => j ≤ p)).image
    fun x => (x.1, ⟨x.2.castSucc, prefixCoefficients ell x.2⟩)

theorem mem_criticalPieceLabels (sign : Bool) {j : Fin m} (hj : j ≤ p) :
    (sign, (⟨j.castSucc, prefixCoefficients ell j⟩ : PacketLabel m)) ∈ criticalPieceLabels p ell := by
  classical
  exact Finset.mem_image.mpr ⟨(sign, j), Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩, rfl⟩

/-- Read the original charges on the fixed set of raw labels and finitely many backgrounds. -/
theorem OriginalCriticalPieceFloor.of_labels (B : DifferentiatedPacketBounds A E) {r : ℝ}
    (raw : ∀ (a : PacketSourceIndex B.toUniformPacketBounds) (label : PacketLabel m),
      (a.sign, label) ∈ criticalPieceLabels p ell → a.atom = .raw a.sign label →
      a.word = [] → a.direction = .path → CriticalPieceMechanism p a.term.mechanism →
      (∃ z, z ∈ a.active) → r ≤ a.term.precision * a.term.costLower)
    (background : ∀ (a : PacketSourceIndex B.toUniformPacketBounds), a.band ≤ p →
      (∃ l, a.atom = .background a.sign a.band l) →
      a.word = [] → a.direction = .path → CriticalPieceMechanism p a.term.mechanism →
      (∃ z, z ∈ a.active) → r ≤ a.term.precision * a.term.costLower) :
    OriginalCriticalPieceFloor B p ell r := by
  intro a band atom word dir selected active
  rcases atom with rawAtom | backgroundAtom
  · exact raw a _ (mem_criticalPieceLabels a.sign band) rawAtom word dir selected active
  · exact background a band backgroundAtom word dir selected active

private theorem criticalPieceMechanism_of_bounded {i : ι} {sign : Bool}
    {q : Fin (G.packet i sign).sourceCount} (h : BoundedCriticalSource G i sign q) :
    CriticalPieceMechanism p ((G.packet i sign).source q).mechanism := by
  cases eq : ((G.packet i sign).source q).mechanism with
  | cutoff =>
    simp only [BoundedCriticalSource, BoundedCriticalMechanism, CriticalPieceMechanism, eq] at h ⊢
    obtain ⟨child, hp, positive, first⟩ := h
    exact ⟨child, hp.le, positive, first⟩
  | join => simp only [CriticalPieceMechanism, eq]

private theorem criticalPieceMechanism_of_rectangle {i : ι} {sign : Bool} (hp : 0 < p.val)
    {q : Fin (G.packet i sign).sourceCount} {z : ℂ} (h : CriticalRectangleSource G hp i sign q z) :
    CriticalPieceMechanism p ((G.packet i sign).source q).mechanism := by
  cases eq : ((G.packet i sign).source q).mechanism with
  | cutoff =>
    simp only [CriticalRectangleSource, CriticalRectangleMechanism, CriticalPieceMechanism, eq] at h ⊢
    obtain ⟨child, hp, positive, first, _⟩ := h
    exact ⟨child, hp, positive, first⟩
  | join => simp only [CriticalPieceMechanism, eq]

/-- Pay both estimates from the original sources of the same selected packet. -/
theorem critical_coupled_floors_of_original (B : DifferentiatedPacketBounds A E) {r : ℝ}
    (origins : ∀ i sign q,
      let j := (G.packet i sign).sourceBand q
      PieceSourceOrigin B i sign j ⟨j.castSucc, prefixCoefficients ell j⟩ ((G.packet i sign).source q) ∨
        r ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower)
    (original : OriginalCriticalPieceFloor B p ell (2 * r)) :
    BoundedCriticalSourceFloor G r ∧
      ∀ i sign (hp : 0 < p.val) q z, ((G.packet i sign).source q).value z ≠ 0 →
        CriticalRectangleSource G hp i sign q z →
        r ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower := by
  have payment i sign q z (active : ((G.packet i sign).source q).value z ≠ 0)
      (selected : CriticalPieceMechanism p ((G.packet i sign).source q).mechanism) :
      r ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower := by
    rcases origins i sign q with origin | seam
    · have paid := origin.measured_floor_of_read active (fun {_} t => CriticalPieceMechanism p t) selected (by
        intro a _ signEq bandEq atom word dir hactive mechanism
        apply original a (bandEq.symm ▸ (G.packet i sign).sourceBand_le q) ?_ word dir mechanism ⟨z, hactive⟩
        rw [signEq, bandEq]
        exact atom)
      linarith only [paid]
    · exact seam
  exact ⟨fun i sign q z active h => payment i sign q z active (criticalPieceMechanism_of_bounded h),
    fun i sign hp q z active h => payment i sign q z active (criticalPieceMechanism_of_rectangle hp h)⟩

#print axioms OriginalCriticalPieceFloor.of_labels
#print axioms critical_coupled_floors_of_original

end Hilbert16.CleanRoom
