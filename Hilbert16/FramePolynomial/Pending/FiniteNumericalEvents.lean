import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint

/- Choose a finite enumeration of the index type. Combine event witnesses
by finite induction: use the maximum of the two constant floors and append
the two comparison lists. Each later threshold containing that list
contains both original lists, and the family-expression condition is kept.
The empty case is the event for True with constant zero and an empty list. -/
private theorem eventuallyInFamilyThreshold_mono
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι}
    {P Q : ℝ → RateThreshold m → Prop}
    (h : EventuallyInFamilyThreshold A P)
    (hle : ∀ K H, P K H → Q K H) :
    EventuallyInFamilyThreshold A Q := by
  rcases h with ⟨K₀, H₀, h_in, hP⟩
  exact ⟨K₀, H₀, h_in, fun K H hK hH => hle K H (hP K H hK hH)⟩

private theorem eventuallyInFamilyThreshold_and
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι}
    {P Q : ℝ → RateThreshold m → Prop}
    (hP : EventuallyInFamilyThreshold A P)
    (hQ : EventuallyInFamilyThreshold A Q) :
    EventuallyInFamilyThreshold A (fun K H => P K H ∧ Q K H) := by
  rcases hP with ⟨K₁, H₁, h_in₁, hP₁⟩
  rcases hQ with ⟨K₂, H₂, h_in₂, hQ₂⟩
  refine ⟨max K₁ K₂, ⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he₁ | he₂
    · exact h_in₁ e he₁
    · exact h_in₂ e he₂
  · intro K H hK hH
    have hK₁ : K₁ ≤ K := le_trans (le_max_left K₁ K₂) hK
    have hK₂ : K₂ ≤ K := le_trans (le_max_right K₁ K₂) hK
    have hH₁ : ∀ e ∈ H₁.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append.mpr (Or.inl he))
    have hH₂ : ∀ e ∈ H₂.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append.mpr (Or.inr he))
    exact ⟨hP₁ K H hK₁ hH₁, hQ₂ K H hK₂ hH₂⟩

private theorem frameEventuallyInFamilyThreshold_fin
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι}
    (N : ℕ) (P : Fin N → ℝ → RateThreshold m → Prop)
    (h : ∀ i, EventuallyInFamilyThreshold A (P i)) :
    EventuallyInFamilyThreshold A (fun K H => ∀ i, P i K H) := by
  induction N with
  | zero =>
    refine ⟨0, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      cases he
    · intro K H _ _ i
      exact i.elim0
  | succ N ih =>
    have h0 : EventuallyInFamilyThreshold A (P 0) := h 0
    have hrest : EventuallyInFamilyThreshold A (fun K H => ∀ j : Fin N, P (Fin.succ j) K H) :=
      ih (fun j => P (Fin.succ j)) (fun j => h (Fin.succ j))
    have hand := eventuallyInFamilyThreshold_and h0 hrest
    refine eventuallyInFamilyThreshold_mono hand ?_
    intro K H ⟨hP0, hPrest⟩ i
    exact Fin.cases hP0 (fun j => hPrest j) i

/-- Finitely many events on one controlled family have a common constant and threshold.
Source: 03-separation.tex:91–105,149–204; 04-calculus.tex:59–70. -/
theorem frameEventuallyInFamilyThreshold_finite
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι σ : Type}
    {A : ControlledPacketTests F b R ι} [Finite σ]
    (P : σ → ℝ → RateThreshold m → Prop)
    (h : ∀ s, EventuallyInFamilyThreshold A (P s)) :
    EventuallyInFamilyThreshold A (fun K H => ∀ s, P s K H) := by
  rcases Finite.exists_equiv_fin σ with ⟨N, ⟨e⟩⟩
  have hfin := frameEventuallyInFamilyThreshold_fin N (fun i => P (e.symm i)) (fun i => h (e.symm i))
  refine eventuallyInFamilyThreshold_mono hfin ?_
  intro K H hP s
  have hs := hP (e s)
  have h_eq : e.symm (e s) = s := e.left_inv s
  rw [h_eq] at hs
  exact hs

end Hilbert16.FramePolynomial
