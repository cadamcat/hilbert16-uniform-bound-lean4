import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalModels.CompactComplexRoom
import Hilbert16.TerminalModels.CompactComplexRoomStatement
import Hilbert16.TerminalModels.ContactEulerFields
/-! # Fixed finite complex contact rooms before all geometric widths -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Metric

/-- The original compact baseline tuple fixes a finite family of larger
contact balls and one positive radius BEFORE every later profile tolerance.
The same chosen ball admits all relative clocks below that radius.
Source: 09-subdivision.tex:115–145,384–401; 10-terminal.tex:64–80. -/
theorem finite_contact_euler_rooms
    {n : ℕ} (q : ℝ) (r : Fin n → ℝ) (g : BoundedAnalyticField n)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hinside : K ⊆ g.domain) :
    ∃ (room : ℝ) (count : ℕ) (center : Fin count → ComplexSpace n),
      0 < room ∧ (∀ j, center j ∈ K ∧
        ball (Fin.snoc (center j) (0 : ℂ) : ComplexSpace (n + 1)) (4 * room) ⊆ (contactEulerField q r g).domain) ∧
      ∀ c ∈ K, ∃ j, ∀ s : ℂ, ‖s‖ < room →
        (Fin.snoc c s : ComplexSpace (n + 1)) ∈ ball (Fin.snoc (center j) (0 : ℂ) : ComplexSpace (n + 1)) room := by
  classical
  let Kzero : Set (ComplexSpace (n + 1)) := (fun c : ComplexSpace n => Fin.snoc c (0 : ℂ)) '' K
  have hcont : Continuous (fun c : ComplexSpace n => (Fin.snoc c (0 : ℂ) : ComplexSpace (n + 1))) :=
    by
      apply continuous_pi
      intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa only [Fin.snoc_last] using
          (continuous_const : Continuous (fun _ : ComplexSpace n => (0 : ℂ)))
      · simpa only [Fin.snoc_castSucc] using
          (continuous_apply k : Continuous (fun c : ComplexSpace n => c k))
  have hzero : IsCompact Kzero := hK.image hcont
  have hzeroInside : Kzero ⊆ (contactEulerField q r g).domain := by
    rintro z ⟨c, hc, rfl⟩
    exact (contactEulerField_zero_section q r g c (hinside hc)).1
  obtain ⟨room, count, centers, hroom, hcenters, hballs⟩ :=
    compact_complex_room_proof (n + 1) Kzero (contactEulerField q r g).domain hzero
      (contactEulerField q r g).domain_open hzeroInside
  have hselect : ∀ j : Fin count, ∃ c ∈ K, Fin.snoc c (0 : ℂ) = centers j := by
    intro j
    exact (hcenters j).1
  choose center hcenter heq using hselect
  refine ⟨room, count, center, hroom, ?_, ?_⟩
  · intro j
    exact ⟨hcenter j, by simpa only [heq] using (hcenters j).2⟩
  · intro c hc
    obtain ⟨j, hj⟩ := hballs (Fin.snoc c 0) ⟨c, hc, rfl⟩
    rw [← heq] at hj
    refine ⟨j, ?_⟩
    intro s hs
    rw [mem_ball, dist_pi_lt_iff hroom] at hj ⊢
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa only [Fin.snoc_last, dist_zero_right] using hs
    · simpa only [Fin.snoc_castSucc] using hj k.castSucc

#print axioms finite_contact_euler_rooms

end Hilbert16.TerminalModels
