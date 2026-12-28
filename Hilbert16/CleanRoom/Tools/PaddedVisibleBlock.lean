import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PaddedQuietCopy
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.PromotionSelectedChangeAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberLayout
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.Retest.PrefixSupport
/-! # The padded block of a visible response

A visible response read with its scalings as their widths and padded with a
selection before each correction is a block for the replay: a regular layout
with the old records, the stored records, the closed quiet start, every
correction after the start following a selection, no restriction, the bounds of
the response at every order in the size of its distinguished scalar, the charges
of the response, the unit of the scalar at the end, and the clock, hits and
start reading of the response.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:59–98,233–262,383–401,627–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The operations of a change other than a restriction are no restrictions. -/
theorem Change.instructions_ne_restrict {m k : ℕ} (c : Change m k) (hc : ∀ l, c ≠ .restrict l) :
    ∀ i ∈ c.instructions, ∀ l, i ≠ Instruction.restrict l := by
  intro i hi l
  rintro rfl
  cases c <;> simp_all [Change.instructions, Replacement.thickness, Replacement.regular, Replacement.withFresh,
    Replacement.system, Replacement.promotion]

namespace Segment

variable {X I V : Endpoint source}

theorem asThickness_stores (C : Segment X I V) (h : C.StoresRecords) : C.asThickness.StoresRecords := by
  intro j hj
  obtain ⟨t, d, l, z, at_t, keep⟩ := h j hj
  refine ⟨t, d, l, z, ?_, ?_⟩
  · change (C.changes.map Change.asThickness)[t]? = some _
    rw [List.getElem?_map, at_t]
    rfl
  · change Change.preserves ((C.changes.map Change.asThickness).take t) _ _
    rw [← List.map_take, Change.asThickness_preserves]
    exact keep

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The padded block of a visible response, with its scalings read as their
widths. -/
theorem padded_visible_block (S : Segment X I V) {r : ℕ} {L : Layout S 0 r} (i : Fin (X.d+1))
    (resp : S.VisibleResponse i L) :
    ∃ (L' : Layout S.asThickness.padded 0 r) (reg' : L'.Regular),
      L'.records = L.records ∧ S.asThickness.padded.StoresRecords ∧
      S.asThickness.padded.retention.Closed S.asThickness.padded.clock ∧
      S.asThickness.padded.retention.NoQuietStores ∧
      Instruction.SelectsBeforeCorrections ((V.padAfter I.path.length).instructions.drop I.path.length) ∧
      (∀ c ∈ S.asThickness.padded.changes, ∀ j ∈ c.instructions, ∀ l, j ≠ .restrict l) ∧
      (∀ order : ℕ, ∃ powers : Powers, L'.Bounds
        (S.asThickness.padded.hitScale (fun a => min 1 |X.samples i (S.clock a)|)) order powers none) ∧
      S.asThickness.padded.chargesAtHits (fun a => min 1 |X.samples i (S.clock a)|) ∧
      (V.padAfter I.path.length).UnitAt (S.asThickness.padded.outputSlot i reg'.1.slots) ∧
      S.asThickness.padded.index = S.index ∧
      I.indexAt (V.padAfter I.path.length) S.asThickness.padded.earlier = I.indexAt V S.earlier ∧
      S.asThickness.padded.atStart = S.atStart := by
  set σ : ℕ → ℝ := fun a => min 1 |X.samples i (S.clock a)| with hσ
  have regT : L.asThickness.Regular := L.asThickness_regular resp.regular
  have q := S.asThickness.padded_quietCopy
  have hitsB := q.hits strictMono_id regT.1
  obtain ⟨L', _, hrec, _, hanchor, hsquare, hdomain, houtput, regOf⟩ := q.layout hitsB L.asThickness regT
  have scale : ∀ j' c', S.asThickness.padded.changes[j']? = some c' →
      S.asThickness.padded.SelectedScalingAdmission j' c' := by
    intro j' c' h
    rcases (padChanges_quietly S.asThickness.changes).new_place h with quiet | ⟨j, hj, _⟩
    · cases c' <;> first | trivial | (simp only [Change.SelectOrCut] at quiet)
    · have ns := S.asThickness_noScaling j c' hj
      cases c' <;> first | trivial | exact False.elim ns
  have reg' := regOf (q.validChange S.asThickness.padded_stages scale regT.2.2.1)
  have width : ∀ a, S.asThickness.padded.hitScale σ a = S.asThickness.hitScale σ (id a) := fun a =>
    congrArg σ (congrFun (S.asThickness.earlier.padAfter_indexAt le_rfl) a)
  refine ⟨L', reg', eq_of_heq hrec, q.stores (S.asThickness_stores resp.stores), resp.recipe, resp.quiet,
    S.asThickness.padded_selectsBeforeCorrections, ?_, ?_, ?_, resp.unit, S.asThickness.padded_index,
    S.asThickness.earlier.padAfter_indexAt le_rfl, S.asThickness.padded_atStart⟩
  · intro c hc j hj l
    exact Change.instructions_ne_restrict c (fun l' e => reg'.2.1 l' (e ▸ hc)) j hj l
  · intro order
    obtain ⟨D, ctrl⟩ := resp.control order
    have bT : L.asThickness.Bounds (S.asThickness.hitScale σ) order (D.powers D.shape.length) none :=
      ctrl.2.2.2.2
    have bM := L.asThickness.selected_member_bounds (Endpoint.selectedFields_self X) L' id strictMono_id
      hanchor hsquare hdomain houtput bT
    refine ⟨D.powers D.shape.length, ?_⟩
    have e : S.asThickness.padded.hitScale σ = S.asThickness.hitScale σ ∘ id := funext width
    rw [e]
    exact bM
  · have pos : ∀ᶠ a in atTop, 0 ≤ σ (I.indexAt V S.earlier a) :=
      Eventually.of_forall fun a => le_min zero_le_one (abs_nonneg _)
    obtain ⟨D₀, ctrl₀⟩ := resp.control 0
    have chS : S.chargesAtHits σ := fun γ mem => ctrl₀.2.1.moderate_at_hit pos γ mem
    have chT : S.asThickness.chargesAtHits σ := by
      intro γ mem
      change γ ∈ Factors.inventory I.F I.instructions (S.changes.map Change.asThickness) at mem
      rw [Change.asThickness_inventory] at mem
      exact chS γ mem
    exact q.charges (fun _ => rfl) HEq.rfl width chT

#print axioms padded_visible_block

end Segment

end Hilbert16.CleanRoom
