import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # Two-sided power bounds for the actual monomial charges

The bounds on the generators multiply at the same current inputs.
At the first stage of a lifted calculation this applies to the width
in the transverse instruction at the image of the completed hit.
Source: `05-elimination.tex:69–82,254–269,419–423,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Factors

variable {m k : ℕ} {a b : Space m} {scale : ℕ → Space m} {ρ : ℕ → ℝ}

theorem moderate.add (ha : moderate a scale ρ) (hb : moderate b scale ρ)
    (pos : ∀ᶠ i in atTop, 0 ≤ ρ i) : moderate (a + b) scale ρ := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  refine ⟨p + q, ?_⟩
  filter_upwards [hp, hq, pos] with i h₁ h₂ hi
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add, Real.exp_add, pow_add,
    mul_inv]
  exact ⟨mul_le_mul h₁.1 h₂.1 (pow_nonneg hi _) (Real.exp_pos _).le,
    mul_le_mul h₁.2 h₂.2 (pow_nonneg hi _) (inv_nonneg.mpr (Real.exp_pos _).le)⟩

theorem moderate_of_generated {S : Finset (Space m)} (h : generated S a)
    (generators : ∀ γ ∈ S, moderate γ scale ρ)
    (pos : ∀ᶠ i in atTop, 0 ≤ ρ i) : moderate a scale ρ := by
  unfold generated at h
  refine AddSubmonoid.closure_induction (motive := fun γ _ => moderate γ scale ρ)
    (fun γ hγ => generators γ hγ) ?_ (fun _ _ _ _ ha hb => ha.add hb pos) h
  exact ⟨0, Eventually.of_forall fun _ => by simp⟩

theorem width_mem_inventory (F : FlagSignature m k) (ps : List Instruction)
    {c : Change m k} {cs : List (Change m k)} (hc : c ∈ cs)
    (h : a ∈ widthCosts F c) : a ∈ inventory F ps cs := by
  induction cs generalizing ps with
  | nil => cases hc
  | cons d cs ih =>
    rw [inventory]
    rcases List.mem_cons.mp hc with rfl | tail
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ (ih _ tail)

end Factors

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Y J D : Endpoint source}
  {V : Segment X I E} {C : Segment Y J D} {L : Layout C e r}
  {profile : PrefixData I} {ρ : ℕ → ℝ} {order : ℕ}

theorem PrefixInvariant.moderate_at_hit (h : PrefixInvariant V profile ρ order)
    (pos : ∀ᶠ i in atTop, 0 ≤ ρ (I.indexAt E V.earlier i)) (γ : Space I.m)
    (member : γ ∈ Factors.inventory I.F I.instructions V.changes) :
    Factors.moderate γ (fun a => I.field.scale (V.atStart (E.anchors.point a)))
      (ρ ∘ I.indexAt E V.earlier) := by
  have atI := (h.2.2.2.1 0 (Nat.zero_le _)).2
  rw [V.stage_zero] at atI
  obtain ⟨old, same, bounds⟩ := atI
  exact Factors.moderate_of_generated (h.1.2.2.2.2 γ member) bounds pos

theorem LiftRequest.Chronological.thickness_width {R : LiftRequest X I L}
    (h : R.Chronological V) {d l : ℕ} {c : Space l} {u : Space 1}
    {t : ThicknessFloor d l I.m I.k} (mode : R.mode = .thickness c u t) :
    t.width.exponent ∈ Factors.inventory I.F I.instructions V.changes := by
  obtain ⟨_, _, depth, extra, perm, rest, _, shape, _⟩ := h
  rw [shape, mode]
  apply Factors.width_mem_inventory _ _ (List.mem_append_right _ List.mem_cons_self)
  exact List.mem_cons_self

/-- The power bound uses the width at the corrected reference records
before selection, pulled back by the actual clock of the replay.
Source: `05-elimination.tex:178–182,389–400,508–526,668–671`. -/
theorem LiftRequest.chosen_reference_moderation (R : LiftRequest X I L)
    {e' r' : ℕ} {M : Layout V e' r'} {time : ℕ → ℕ} (keep : R.keepsAt M time)
    (inv : PrefixInvariant V profile R.ambientReferenceTransverse order)
    (pos : ∀ᶠ t in atTop, 0 ≤ R.referenceTransverse t)
    (γ : Space I.m) (charged : γ ∈ Factors.inventory I.F I.instructions V.changes) :
    Factors.moderate γ (fun a => I.field.scale (V.atStart (E.anchors.point a)))
      (R.referenceTransverse ∘ time) := by
  have align := R.alignedTransverse keep
  obtain ⟨_, _, _, _, hs, _⟩ := keep
  rw [← align]
  refine inv.moderate_at_hit ?_ γ charged
  change ∀ᶠ a in atTop, 0 ≤ (R.ambientReferenceTransverse ∘ I.indexAt E V.earlier) a
  rw [align]
  exact hs.tendsto_atTop.eventually pos

#print axioms LiftRequest.chosen_reference_moderation
#print axioms Factors.moderate.add
#print axioms Factors.moderate_of_generated
#print axioms Factors.width_mem_inventory
#print axioms PrefixInvariant.moderate_at_hit
#print axioms LiftRequest.Chronological.thickness_width

end Hilbert16.CleanRoom
