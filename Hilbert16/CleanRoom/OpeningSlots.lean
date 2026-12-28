import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenFree
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HistoryPullback
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseFixed
import Hilbert16.CleanRoom.ReverseNearIn
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ThicknessNear
/-! # The slots of the opening

The reverse Taylor block followed by the thickness change reaches a chart
whose anchors are carried to those of the start, whose room contains the
frozen cut balls about its anchors, and in which, for every base slot of
the start, some slot is close in `C^order` to that base slot read at the
transverse center through the coordinate map.
Source: `05-elimination.tex:233–293,319–332,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

theorem opening_slots_near (calculus : Packages.FormulaPacketClosure source)
    {X : Endpoint source} (V : Segment X H.endpoint H.endpoint)
    (valid : ∀ (j : ℕ) (c : Change M K), V.changes[j]? = some c → V.validChange j c)
    (depth : ℕ) (w : StageWidth H.endpoint) (hw : w.Regular H.endpoint) (power : ℕ)
    (hp : 0 < power) (u : Space 1) (law : Space ((n + 1) + K) → Space 1)
    (hlaw : Tendsto (fun a => law (B.point a)) atTop (𝓝 u))
    (calibrated : ∀ᶠ a in atTop, B.point a (Fin.castAdd K (Fin.last n)) =
      H.value w.formula (B.point a) ^ power * law (B.point a) 0) :
    ∃ (Tag' : Type) (D' : ℕ) (Y' : Fin (D' + 1) → RealPacketField Tag' G (n + 1) (Fin.append b u))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (h : H.endpoint.Earlier H'.endpoint),
      H.endpoint.AnchorsKept H'.endpoint h ∧
      (∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        RoomIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
          (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain) ∧
      ∀ {k' : ℕ} (free : Fin k' → Fin K) (s : Fin (D + 1)) (ρ : ℕ → ℝ) (pw order requested : ℕ),
        order < depth →
        requested + order ≤ depth → 1 ≤ order → 1 ≤ pw → Tendsto ρ atTop (𝓝 0) →
        (∀ᶠ a in atTop, 0 < ρ a) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        (∃ C : ℝ, ∀ᶠ a in atTop, |B.point a (Fin.castAdd K (Fin.last n))| ≤ C * ρ a) →
        ∃ j : Fin (D' + 1), NearIn H'.endpoint.anchors.point
          (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
          (frozenSlice free H'.endpoint.anchors.point) order requested
          (fun _ => (Y' j).value)
          (fun _ x => H.value (.base s) (transverseCenter (Fin.castAdd K (Fin.last n))
            (H.endpoint.inputAt H'.endpoint h x))) := by
  -- the reverse block on the start
  obtain ⟨Y₁, B₁, H₁, W₁, -, -, -, -, kW, idW, -, -, -, slotsW, roomW, v, -, regv, vW⟩ :=
    reverse_block_fixed (fun E => (calculus.1 E).1) V valid (n' := n) rfl depth w hw (D + 1) le_rfl
  have h₁ := W₁.earlier
  -- the anchors of the reverse block are those of the start along its index
  have tend₁ := (Endpoint.indexAt_strictMono h₁).tendsto_atTop
  have anchors₁ : ∀ᶠ a in atTop, B₁.point a = B.point (H.endpoint.indexAt H₁.endpoint h₁ a) := by
    filter_upwards [kW] with a ha
    exact (congrFun idW _).symm.trans ha
  -- the width reads the same values on the reverse block
  have law₁ : Tendsto (fun a => law (B₁.point a)) atTop (𝓝 u) := by
    refine (hlaw.comp tend₁).congr' ?_
    filter_upwards [anchors₁] with a ha
    simp only [Function.comp_apply, ha]
  have calibrated₁ : ∀ᶠ a in atTop, B₁.point a (Fin.castAdd K (Fin.last n)) =
      H₁.value v.formula (B₁.point a) ^ power * law (B₁.point a) 0 := by
    filter_upwards [anchors₁, tend₁.eventually calibrated] with a ha hc
    rw [vW _ (B₁.admissible a), ha]
    exact hc
  obtain ⟨Tag', D', Y', B', H', S, -, -, -, -, -, -, kept, room, near⟩ :=
    H₁.thickness_step_near calculus v regv power hp u law law₁ calibrated₁
  have h := h₁.trans S.earlier
  have input : ∀ x, H.endpoint.inputAt H'.endpoint h x = H₁.endpoint.inputAt H'.endpoint S.earlier x :=
    fun x => (congrFun (Endpoint.inputAt_trans h₁ S.earlier) x).trans (congrFun idW _)
  have index : H.endpoint.indexAt H'.endpoint h =
      H.endpoint.indexAt H₁.endpoint h₁ ∘ H₁.endpoint.indexAt H'.endpoint S.earlier :=
    Endpoint.indexAt_trans h₁ S.earlier
  refine ⟨Tag', D', Y', B', H', h, ?_, ?_, ?_⟩
  · -- anchors
    have k := kW.trans kept
    exact k
  · -- rooms
    intro k' free ρ pw unit roomH
    have r := room free (ρ ∘ H.endpoint.indexAt H₁.endpoint h₁) pw (tend₁.eventually unit)
      (roomW free ρ pw unit roomH)
    exact (congrArg (fun g => RoomIn H'.endpoint.anchors.point (ρ ∘ g) pw
      (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain)
      index).mpr r
  · intro k' free s ρ pw order requested hdepth hacc one hpw lim positive roomH transverse
    have unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1 :=
      positive.and (lim.eventually (ge_mem_nhds one_pos))
    -- the comparison at the start
    have near₀ := H.reverse_nearIn (.base s) rfl (H.positive s) (Fin.last n)
      (by
        show Fin.append b (0 : Space 1) (Fin.natAdd n (0 : Fin 1)) = 0
        rw [Fin.append_right]
        rfl) depth order requested hdepth hacc hpw lim positive
      (frozenSlice free B.point)
      (by
        obtain ⟨c₀, hc₀, ev⟩ := roomH
        refine ⟨c₀, hc₀, ev.mono fun a ha z hz => ?_⟩
        show z ∈ (Y s).core.realDomain
        rw [H.slot_domain s]
        exact ha hz)
      transverse
    -- read on the reverse block, whose input is the identity
    have grow₁ : ∀ l, GrowDIn H₁.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H₁.endpoint h₁)
        pw (frozenSlice free H₁.endpoint.anchors.point) order 0
        (fun _ x => H.endpoint.inputAt H₁.endpoint h₁ x l) := by
      intro l
      have e : (fun (_ : ℕ) x => H.endpoint.inputAt H₁.endpoint h₁ x l) =
          fun _ x => ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin ((n + 1) + K) => ℝ) l x := by
        funext _ x
        rw [idW]
        rfl
      rw [e]
      exact GrowDIn.of_clm _
    have near₁ := NearIn.pullback h₁ kW near₀ grow₁ one (frozenSlice_convex _ _)
      (Eventually.of_forall fun i => frozenSlice_anchor _ _ i) (Endpoint.frozen_into_of h₁ kW free free (fun _ => rfl))
      le_rfl unit
    have room₁ := roomW free ρ pw (unit.mono fun _ h => ⟨h.1.le, h.2⟩) roomH
    have near₁' : NearIn B₁.point (ρ ∘ H.endpoint.indexAt H₁.endpoint h₁) pw
        (frozenSlice free B₁.point) order requested
        (fun _ => H.value ((PacketFormula.base s).reverseTaylor (Fin.last n) depth))
        (fun _ x => H.value (.base s) (transverseCenter (Fin.castAdd K (Fin.last n)) x)) := by
      refine NearIn.congr near₁ ⟨1, one_pos, Eventually.of_forall fun i x _ => ?_⟩
        ((tend₁.eventually unit).mono fun _ h => h.1.le)
      constructor <;> exact Filter.Eventually.of_forall fun y => by rw [idW]; rfl
    -- through the thickness change
    have hd : H₁.endpoint.d ≤ H'.endpoint.d := Endpoint.Earlier.d_le S.earlier
    dsimp only [StageHistory.endpoint] at hd
    have near₂ := near free (ρ ∘ H.endpoint.indexAt H₁.endpoint h₁) pw order requested _ _
      (lim.comp tend₁) (tend₁.eventually positive) one room₁ near₁'
    -- the stored reverse Taylor slot on the new chart
    refine ⟨⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint] at *; omega)⟩, ?_⟩
    have room₂ := room free _ pw ((tend₁.eventually unit).mono fun _ h => ⟨h.1.le, h.2⟩) room₁
    have sides := NearIn.of_room near₂ room₂ H'.endpoint.field.core.realDomain_open
      (f' := fun _ => (Y' ⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint] at *; omega)⟩).value)
      (g' := fun _ x => H.value (.base s) (transverseCenter (Fin.castAdd K (Fin.last n))
        (H.endpoint.inputAt H'.endpoint h x)))
      (fun _ x hx => by
        have e₁ := Endpoint.Earlier.slot S.earlier ⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint]; omega)⟩
          ⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint] at *; omega)⟩ rfl x hx
        have e₂ := slotsW s.val s.isLt _ (Endpoint.Earlier.inside S.earlier x hx)
        exact (e₂.symm.trans e₁.symm))
      (fun _ x _ => (congrArg (fun y => H.value (.base s)
        (transverseCenter (Fin.castAdd K (Fin.last n)) y)) (input x)).symm)
      (((tend₁.comp ((Endpoint.indexAt_strictMono S.earlier).tendsto_atTop)).eventually unit).mono
        fun _ h => h.1.le)
    exact (congrArg (fun g => NearIn H'.endpoint.anchors.point (ρ ∘ g) pw
      (frozenSlice free H'.endpoint.anchors.point) order requested
      (fun _ => (Y' ⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint] at *; omega)⟩).value)
      (fun _ x => H.value (.base s) (transverseCenter (Fin.castAdd K (Fin.last n))
        (H.endpoint.inputAt H'.endpoint h x)))) index).mpr sides

end StageHistory

#print axioms StageHistory.opening_slots_near

end Hilbert16.CleanRoom
