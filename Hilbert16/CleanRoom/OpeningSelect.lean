import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.CarriedCenters
import Hilbert16.CleanRoom.CarriedTools
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HistoryGrowth
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningCarried
import Hilbert16.CleanRoom.OpeningMap
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseCenters
import Hilbert16.CleanRoom.ReverseFixed
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ThicknessAnchored
import Hilbert16.CleanRoom.TransverseFixed
/-! # The opening along prescribed anchors of the start

Between the reverse Taylor block and the thickness change the anchors are
restricted to a subsequence that runs through prescribed indices of the
anchors of the start. The rooms and the scale bound are then needed only
at those indices, and every later anchor of the opening sits over one of
them. Source: `05-elimination.tex:233–302,319–332,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

/-- A scale at prescribed indices, extended by zero. -/
def pickScale (pick : ℕ → ℕ) (ρ : ℕ → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if i ∈ range pick then ρ i else 0

theorem pickScale_pick (pick : ℕ → ℕ) (ρ : ℕ → ℝ) (t : ℕ) :
    pickScale pick ρ (pick t) = ρ (pick t) := by
  unfold pickScale
  rw [if_pos (mem_range_self t)]

theorem pickScale_other {pick : ℕ → ℕ} (ρ : ℕ → ℝ) {i : ℕ} (h : i ∉ range pick) :
    pickScale pick ρ i = 0 := by
  unfold pickScale
  rw [if_neg h]

/-- A property eventually true at the prescribed indices and true at zero
holds eventually for the scale extended by zero. -/
theorem pickScale_eventually {pick : ℕ → ℕ} (hpick : StrictMono pick) {ρ : ℕ → ℝ}
    {p : ℝ → Prop} (zero : p 0) (ev : ∀ᶠ t in atTop, p (ρ (pick t))) :
    ∀ᶠ i in atTop, p (pickScale pick ρ i) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp ev
  refine eventually_atTop.mpr ⟨pick T, fun i hi => ?_⟩
  by_cases h : i ∈ range pick
  · obtain ⟨t, rfl⟩ := h
    rw [pickScale_pick]
    exact hT t (hpick.le_iff_le.mp hi)
  · rw [pickScale_other ρ h]
    exact zero

/-- A room at prescribed indices is a room at all indices for the scale
extended by zero, whose balls are empty elsewhere. -/
theorem RoomIn.of_pick {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {pw : ℕ}
    {slice : ℕ → Set (Space N)} {U : Set (Space N)} {pick : ℕ → ℕ} (hpick : StrictMono pick)
    (hpw : 1 ≤ pw) (room : RoomIn (a ∘ pick) (ρ ∘ pick) pw (slice ∘ pick) U) :
    RoomIn a (pickScale pick ρ) pw slice U := by
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨T, hT⟩ := eventually_atTop.mp ev
  refine ⟨c, hc, eventually_atTop.mpr ⟨pick T, fun i hi x hx => ?_⟩⟩
  by_cases h : i ∈ range pick
  · obtain ⟨t, rfl⟩ := h
    have hx' : x ∈ region (a ∘ pick) (ρ ∘ pick) pw (slice ∘ pick) c t := by
      have e := pickScale_pick pick ρ t
      unfold region at hx ⊢
      rw [e] at hx
      exact hx
    exact hT t (hpick.le_iff_le.mp hi) hx'
  · exfalso
    have hb := hx.1
    rw [pickScale_other ρ h, zero_pow (by omega), mul_zero, Metric.mem_ball] at hb
    exact absurd hb (not_lt.mpr dist_nonneg)

namespace PacketFormula

theorem BoundedNear.comp {n k : ℕ} {a : ℕ → Space (n + k)} {b : Space n}
    {v : Space (n + k) → ℝ} (h : BoundedNear a b v) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    BoundedNear (a ∘ s) b v := by
  obtain ⟨r, M, hr, hM, ev⟩ := h
  exact ⟨r, M, hr, hM, hs.eventually ev⟩

/-- Admissibility is tested along the anchors, so it holds along every
subsequence. -/
theorem Admissible.comp {count n m k : ℕ} {a : ℕ → Space (n + k)} {b : Space n}
    {base : Fin count → Space (n + k) → ℝ} {scale : Space (n + k) → Space m}
    {sel : ℕ → ℕ} (hs : Tendsto sel atTop atTop) (f : PacketFormula count n m k)
    (h : f.Admissible a b base scale) : f.Admissible (a ∘ sel) b base scale := by
  induction f with
  | base _ => trivial
  | ordinary _ => trivial
  | const _ => trivial
  | monomial _ => trivial
  | add f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩
  | mul f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩
  | deriv _ f ih => exact ih h
  | freeDeriv _ f ih => exact ih h
  | analytic r G U args ih =>
    obtain ⟨hU, hG, hreal, hargs, hbound, z, hz, lim⟩ := h
    exact ⟨hU, hG, hreal, fun i => ih i (hargs i), fun i => (hbound i).comp hs, z, hz,
      lim.comp hs⟩

end PacketFormula

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

section plain

variable {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  (H : StageHistory source Y B)

theorem subsequence_inputAt (sel : ℕ → ℕ) (strict : StrictMono sel)
    (h : H.endpoint.Earlier (H.subsequence sel strict).endpoint) :
    H.endpoint.inputAt (H.subsequence sel strict).endpoint h = id :=
  (Endpoint.at_last_step (E := (H.subsequence sel strict).endpoint) (D := H.endpoint)
    (i := .select) (f := id) (s := sel) rfl).choose_spec.1

theorem subsequence_indexAt (sel : ℕ → ℕ) (strict : StrictMono sel)
    (h : H.endpoint.Earlier (H.subsequence sel strict).endpoint) :
    H.endpoint.indexAt (H.subsequence sel strict).endpoint h = sel :=
  (Endpoint.at_last_step (E := (H.subsequence sel strict).endpoint) (D := H.endpoint)
    (i := .select) (f := id) (s := sel) rfl).choose_spec.2

/-- A regular width stays regular along a subsequence of the anchors. -/
theorem width_regular_subsequence (sel : ℕ → ℕ) (strict : StrictMono sel)
    (w : StageWidth H.endpoint) (hw : w.Regular H.endpoint) :
    Width.Regular (H.subsequence sel strict).endpoint w := by
  obtain ⟨adm, bounded, c, hc, lim⟩ := hw
  exact ⟨PacketFormula.Admissible.comp strict.tendsto_atTop _ adm,
    bounded.comp strict.tendsto_atTop, c, hc, lim.comp strict.tendsto_atTop⟩

end plain

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- The opening with the anchors restricted, after the reverse block, to
a subsequence over prescribed indices of the anchors of the start. -/
theorem opening_selected (calculus : Packages.FormulaPacketClosure source)
    {X : Endpoint source} (V : Segment X H.endpoint H.endpoint)
    (valid : ∀ (j : ℕ) (c : Change M K), V.changes[j]? = some c → V.validChange j c)
    (depth : ℕ) (w : StageWidth H.endpoint) (hw : w.Regular H.endpoint) (power : ℕ)
    (hp : 0 < power) (u : Space 1) (pick : ℕ → ℕ) (hpick : StrictMono pick) :
    ∃ (Tag' : Type) (D' : ℕ) (Y' : Fin (D' + 1) → RealPacketField Tag' G (n + 1) (Fin.append b u))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (h : H.endpoint.Earlier H'.endpoint),
      (∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ a, H.endpoint.indexAt H'.endpoint h a = pick (τ a)) ∧
      (∀ (x : Space ((n + 1) + K)) (j : Fin n),
        H.endpoint.inputAt H'.endpoint h x (Fin.castAdd K (Fin.castAdd 1 j)) =
          x (Fin.castAdd K (Fin.castAdd 1 j))) ∧
      (∀ (x : Space ((n + 1) + K)) (i : Fin K),
        H.endpoint.inputAt H'.endpoint h x (Fin.natAdd (n + 1) i) = x (Fin.natAdd (n + 1) i)) ∧
      (∀ᶠ a in atTop,
        (∀ j : Fin n, H'.endpoint.anchors.point a (Fin.castAdd K (Fin.castAdd 1 j)) =
          B.point (H.endpoint.indexAt H'.endpoint h a) (Fin.castAdd K (Fin.castAdd 1 j))) ∧
        ∀ i : Fin K, H'.endpoint.anchors.point a (Fin.natAdd (n + 1) i) =
          B.point (H.endpoint.indexAt H'.endpoint h a) (Fin.natAdd (n + 1) i)) ∧
      (∃ Vo : Segment X H.endpoint H'.endpoint, Vo.retention = V.retention ∧ Vo.clock = V.clock ∧
        (∀ (j : ℕ) (c : Change M K), Vo.changes[j]? = some c → Vo.validChange j c) ∧
        Vo.changes = V.changes ++ reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++
          [.select, (Change.thickness b u ⟨w.shift (D + 1), power, hp⟩ :
            Change H.endpoint.m H.endpoint.k)]) ∧
      (∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ), 1 ≤ pw →
        (∀ᶠ t in atTop, 0 ≤ ρ (pick t) ∧ ρ (pick t) ≤ 1) →
        RoomIn (B.point ∘ pick) (ρ ∘ pick) pw (frozenSlice free (B.point ∘ pick))
          (Y 0).core.realDomain →
        RoomIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
          (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain) ∧
      ∀ {k' : ℕ} (free : Fin k' → Fin K) (s : Fin (D + 1)) (ρ : ℕ → ℝ) (pw order requested : ℕ),
        order < depth → requested + order ≤ depth → 1 ≤ order → 1 ≤ pw →
        Tendsto (ρ ∘ pick) atTop (𝓝 0) → (∀ᶠ t in atTop, 0 < ρ (pick t)) →
        RoomIn (B.point ∘ pick) (ρ ∘ pick) pw (frozenSlice free (B.point ∘ pick))
          (Y 0).core.realDomain →
        (∃ C : ℝ, ∀ᶠ t in atTop, |H.value w.formula
          (transverseCenter (Fin.castAdd K (Fin.last n)) (B.point (pick t)))| ^ power ≤
            C * ρ (pick t)) →
        ∃ j : Fin (D' + 1), NearIn H'.endpoint.anchors.point
          (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
          (frozenSlice free H'.endpoint.anchors.point) order requested
          (fun _ => (Y' j).value)
          (fun _ x => H.value (.base s) (transverseCenter (Fin.castAdd K (Fin.last n))
            (H.endpoint.inputAt H'.endpoint h x))) := by
  have center : (Fin.append b (0 : Space 1) : Space (n + 1)) (Fin.last n) = 0 := by
    rw [show (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right]
    rfl
  -- the reverse block on the start
  obtain ⟨Y₁, B₁, H₁, W₁, hret, hclock, validW, hch, kW, idW, ⟨N, hN⟩, -, -, slotsW, roomW, v, hv,
    regv, vW⟩ :=
    reverse_block_fixed (fun E => (calculus.1 E).1) V valid (n' := n) rfl depth w hw (D + 1) le_rfl
  have h₁ := W₁.earlier
  have anchors₁ : ∀ᶠ a in atTop, B₁.point a = B.point (a + N) := by
    filter_upwards [kW] with a ha
    rw [← hN]
    exact (congrFun idW _).symm.trans ha
  -- the selection of anchors over the prescribed indices
  have pickN : ∀ a, N ≤ pick (a + N) := fun a =>
    le_trans (Nat.le_add_left N a) (hpick.id_le (a + N))
  obtain ⟨sel, hsel, strict⟩ : ∃ sel : ℕ → ℕ, (∀ a, sel a + N = pick (a + N)) ∧ StrictMono sel := by
    refine ⟨fun a => pick (a + N) - N, fun a => Nat.sub_add_cancel (pickN a), fun a a' lt => ?_⟩
    have e := hpick (show a + N < a' + N by omega)
    have e₁ := pickN a
    have e₂ := pickN a'
    show pick (a + N) - N < pick (a' + N) - N
    omega
  have hs : H₁.endpoint.Earlier (H₁.subsequence sel strict).endpoint :=
    H₁.subsequence_earlier sel strict
  have regs : Width.Regular (H₁.subsequence sel strict).endpoint v :=
    H₁.width_regular_subsequence sel strict v regv
  have anchorsS : ∀ᶠ a in atTop,
      (H₁.subsequence sel strict).endpoint.anchors.point a = B.point (pick (a + N)) := by
    filter_upwards [strict.tendsto_atTop.eventually anchors₁] with a ha
    show B₁.point (sel a) = _
    rw [ha, hsel]
  -- the thickness change with a constant passive value
  obtain ⟨Tag', D', Y', B', H', S, -, -, hS, validS, lower, freeΦ, transverse, -, room, ⟨jv, stored⟩,
    carried, vanish⟩ := (H₁.subsequence sel strict).thickness_step_anchored calculus v regs power hp u
      (fun _ => u) tendsto_const_nhds
  have h₁s := h₁.trans hs
  have h := h₁s.trans S.earlier
  have idHs : ∀ y, H.endpoint.inputAt (H₁.subsequence sel strict).endpoint h₁s y = y := fun y =>
    (congrFun (Endpoint.inputAt_trans h₁ hs) y).trans
      ((congrArg (H.endpoint.inputAt H₁.endpoint h₁)
        (congrFun (H₁.subsequence_inputAt sel strict hs) y)).trans (congrFun idW y))
  have input : ∀ x, H.endpoint.inputAt H'.endpoint h x =
      (H₁.subsequence sel strict).endpoint.inputAt H'.endpoint S.earlier x := fun x =>
    (congrFun (Endpoint.inputAt_trans h₁s S.earlier) x).trans (idHs _)
  have index : ∀ a, H.endpoint.indexAt H'.endpoint h a =
      pick ((H₁.subsequence sel strict).endpoint.indexAt H'.endpoint S.earlier a + N) := by
    intro a
    have e₁ := congrFun (Endpoint.indexAt_trans h₁s S.earlier) a
    have e₂ := congrFun (Endpoint.indexAt_trans h₁ hs)
      ((H₁.subsequence sel strict).endpoint.indexAt H'.endpoint S.earlier a)
    have e₃ := H₁.subsequence_indexAt sel strict hs
    simp only [Function.comp_apply] at e₁ e₂
    rw [e₁, e₂, e₃, hN, hsel]
  have tendS := (Endpoint.indexAt_strictMono S.earlier).tendsto_atTop
  have strictS := Endpoint.indexAt_strictMono S.earlier
  -- the rooms of the opening
  have rooms : ∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ), 1 ≤ pw →
      (∀ᶠ t in atTop, 0 ≤ ρ (pick t) ∧ ρ (pick t) ≤ 1) →
      RoomIn (B.point ∘ pick) (ρ ∘ pick) pw (frozenSlice free (B.point ∘ pick))
        (Y 0).core.realDomain →
      RoomIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
        (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain := by
    intro k' free ρ pw hpw unit roomH
    have roomI : RoomIn B.point (pickScale pick ρ) pw (frozenSlice free B.point)
        (Y 0).core.realDomain :=
      RoomIn.of_pick (slice := frozenSlice free B.point) hpick hpw roomH
    have unitI := pickScale_eventually hpick (p := fun r => 0 ≤ r ∧ r ≤ 1)
      ⟨le_rfl, zero_le_one⟩ unit
    have r₁ := (roomW free (pickScale pick ρ) pw unitI roomI).comp strict.tendsto_atTop
    have ρs : (pickScale pick ρ ∘ H.endpoint.indexAt H₁.endpoint h₁) ∘ sel =
        fun a => ρ (pick (a + N)) := by
      funext a
      simp only [Function.comp_apply]
      rw [hN, hsel, pickScale_pick]
    rw [ρs] at r₁
    have unitS : ∀ᶠ a in atTop, 0 ≤ ρ (pick (a + N)) ∧ ρ (pick (a + N)) ≤ 1 :=
      (tendsto_add_atTop_nat N).eventually unit
    have r₂ := room free (fun a => ρ (pick (a + N))) pw unitS r₁
    have e : (fun a => ρ (pick (a + N))) ∘ (H₁.subsequence sel strict).endpoint.indexAt
        H'.endpoint S.earlier = ρ ∘ H.endpoint.indexAt H'.endpoint h := by
      funext a
      simp only [Function.comp_apply]
      rw [index]
    exact (congrArg (fun g => RoomIn H'.endpoint.anchors.point g pw
      (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain) e).mp r₂
  -- the segment of the opening
  have segment : ∃ Vo : Segment X H.endpoint H'.endpoint, Vo.retention = V.retention ∧
      Vo.clock = V.clock ∧
      (∀ (j : ℕ) (c : Change M K), Vo.changes[j]? = some c → Vo.validChange j c) ∧
      Vo.changes = V.changes ++ reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++
        [.select, (Change.thickness b u ⟨w.shift (D + 1), power, hp⟩ :
          Change H.endpoint.m H.endpoint.k)] := by
    obtain ⟨Ss, hSs⟩ : ∃ Ss : Segment H₁.endpoint H₁.endpoint (H₁.subsequence sel strict).endpoint,
        Ss.changes = [.select] :=
      ⟨Segment.single hs rfl rfl .select (H₁.subsequence_instructions sel strict).symm, rfl⟩
    have valid₁ := Segment.extend_valid W₁ Ss validW fun j c hc => by
      rw [hSs] at hc
      rcases j with _ | j
      · cases Option.some.inj hc
        trivial
      · simp at hc
    refine ⟨(W₁.extend Ss).extend S, hret, hclock, ?_, ?_⟩
    · refine Segment.extend_valid_tail (W₁.extend Ss) S valid₁ fun j c hc =>
        Or.inr ⟨?_, validS j c hc⟩
      have hc' := (congrArg (fun l => l[j]? = some c) hS).mp hc
      rcases j with _ | j
      · exact ⟨_, _, b, u, ⟨v, power, hp⟩, (Option.some.inj hc').symm⟩
      · cases hc'
    · have whole : (reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth).take (D + 1) =
          reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth :=
        List.take_of_length_le (by simp [reverseBlock])
      have last : Change.cast (W₁.extend Ss).sameFlag.symm (W₁.extend Ss).sameFree.symm
          (Change.thickness b u ⟨v, power, hp⟩) =
          (Change.thickness b u ⟨w.shift (D + 1), power, hp⟩ : Change H.endpoint.m H.endpoint.k) :=
        Change.thickness_congr (by first | omega | (dsimp only [StageHistory.endpoint]; omega))
          b u ⟨v, power, hp⟩ ⟨w.shift (D + 1), power, hp⟩ hv rfl
      calc ((W₁.extend Ss).extend S).changes
          = (W₁.extend Ss).changes ++ S.changes.map
              (Change.cast (W₁.extend Ss).sameFlag.symm (W₁.extend Ss).sameFree.symm) :=
            Segment.extend_changes _ S
        _ = (W₁.changes ++ Ss.changes.map (Change.cast W₁.sameFlag.symm W₁.sameFree.symm)) ++
              S.changes.map
                (Change.cast (W₁.extend Ss).sameFlag.symm (W₁.extend Ss).sameFree.symm) :=
            congrArg (· ++ _) (Segment.extend_changes W₁ Ss)
        _ = (V.changes ++ (reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth).take (D + 1) ++
              [Change.cast W₁.sameFlag.symm W₁.sameFree.symm .select]) ++
            [Change.cast (W₁.extend Ss).sameFlag.symm (W₁.extend Ss).sameFree.symm
              (Change.thickness b u ⟨v, power, hp⟩)] :=
            congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) hch (congrArg (List.map _) hSs))
              (congrArg (List.map _) hS)
        _ = V.changes ++ reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++
            [.select, (Change.thickness b u ⟨w.shift (D + 1), power, hp⟩ :
              Change H.endpoint.m H.endpoint.k)] := by
            rw [whole, last, List.append_assoc]
            rfl
  refine ⟨Tag', D', Y', B', H', h,
    ⟨fun a => (H₁.subsequence sel strict).endpoint.indexAt H'.endpoint S.earlier a + N,
      fun a a' lt => Nat.add_lt_add_right (strictS lt) N, index⟩,
    fun x j => (congrFun (input x) _).trans (lower x j),
    fun x i => (congrFun (input x) _).trans (freeΦ x i), ?_, segment, rooms, ?_⟩
  · filter_upwards [carried, tendS.eventually anchorsS] with a ha hb
    exact ⟨fun j => (ha.1 j).trans ((congrFun hb _).trans
        (congrArg (fun t => B.point t (Fin.castAdd K (Fin.castAdd 1 j))) (index a).symm)),
      fun i => (ha.2.1 i).trans ((congrFun hb _).trans
        (congrArg (fun t => B.point t (Fin.natAdd (n + 1) i)) (index a).symm))⟩
  intro k' free s ρ pw order requested hdepth hacc one hpw lim positive roomH scale
  let τ : ℕ → ℕ := fun a => (H₁.subsequence sel strict).endpoint.indexAt H'.endpoint S.earlier a + N
  have tendτ : Tendsto τ atTop atTop := (tendsto_add_atTop_nat N).comp tendS
  have hσ : H.endpoint.indexAt H'.endpoint h = pick ∘ τ := funext index
  have tend := (Endpoint.indexAt_strictMono h).tendsto_atTop
  have unitP : ∀ᶠ t in atTop, 0 < ρ (pick t) ∧ ρ (pick t) ≤ 1 :=
    positive.and (lim.eventually (ge_mem_nhds one_pos))
  have room' := rooms free ρ pw hpw (unitP.mono fun _ h => ⟨h.1.le, h.2⟩) roomH
  have unitσ : ∀ᶠ a in atTop, 0 < (ρ ∘ H.endpoint.indexAt H'.endpoint h) a ∧
      (ρ ∘ H.endpoint.indexAt H'.endpoint h) a ≤ 1 := by
    filter_upwards [tendτ.eventually unitP] with a ha
    simp only [Function.comp_apply]
    rw [index]
    exact ha
  have limσ : Tendsto (ρ ∘ H.endpoint.indexAt H'.endpoint h) atTop (𝓝 0) :=
    (lim.comp tendτ).congr fun a => by
      simp only [Function.comp_apply]
      rw [index]
  have posσ : ∀ᶠ a in atTop, 0 < (ρ ∘ H.endpoint.indexAt H'.endpoint h) a :=
    unitσ.mono fun _ h => h.1
  have roomσ : RoomIn (B.point ∘ H.endpoint.indexAt H'.endpoint h)
      (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
      (frozenSlice free (B.point ∘ H.endpoint.indexAt H'.endpoint h)) (Y 0).core.realDomain := by
    rw [hσ]
    exact roomH.comp tendτ
  -- the images of the new anchors in the start chart
  have convq : ∀ j : Fin (n + 1), Tendsto (fun a => H.endpoint.inputAt H'.endpoint h
      (H'.endpoint.anchors.point a) (Fin.castAdd K j)) atTop
      (𝓝 ((Fin.append b (0 : Space 1) : Space (n + 1)) j)) := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [center]
      exact vanish.congr fun a => (congrFun (input _) _).symm
    | cast j =>
      have lim₁ := (tendsto_pi_nhds.mp
        ((reindex B₁ sel strict).ordinary_converges.comp tendS)) (Fin.castSucc j)
      refine lim₁.congr' ?_
      filter_upwards [carried] with a ha
      exact ((ha.1 j).symm.trans (lower _ j).symm).trans (congrFun (input _) _).symm
  have freeq : ∀ᶠ a in atTop, ∀ l, H.endpoint.inputAt H'.endpoint h
      (H'.endpoint.anchors.point a) (Fin.natAdd (n + 1) l) =
      B.point (H.endpoint.indexAt H'.endpoint h a) (Fin.natAdd (n + 1) l) := by
    filter_upwards [carried, tendS.eventually anchorsS] with a ha hb l
    exact (congrFun (input _) _).trans ((freeΦ _ l).trans ((ha.2.1 l).trans ((congrFun hb _).trans
      (congrArg (fun t => B.point t (Fin.natAdd (n + 1) l)) (index a).symm))))
  -- the width at the transverse center of the images is the width at the old centers
  obtain ⟨r₀, hr₀, room₀⟩ := (H₁.subsequence sel strict).room_of_anchor_free (.base 0) rfl
  have ordB₁ : ∀ᶠ a in atTop, ∀ j, dist ((reindex B₁ sel strict).point a (Fin.castAdd K j))
      ((Fin.append b (0 : Space 1) : Space (n + 1)) j) < r₀ :=
    Filter.eventually_all.mpr fun j =>
      Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp (reindex B₁ sel strict).ordinary_converges) j)
        r₀ hr₀
  have widthEq : ∀ᶠ a in atTop, H₁.value v.formula (transverseCenter (Fin.castAdd K (Fin.last n))
      ((H₁.subsequence sel strict).endpoint.inputAt H'.endpoint S.earlier
        (H'.endpoint.anchors.point a))) =
      H.value w.formula (transverseCenter (Fin.castAdd K (Fin.last n))
        (B.point (H.endpoint.indexAt H'.endpoint h a))) := by
    filter_upwards [carried, tendS.eventually anchorsS, tendS.eventually room₀,
      tendS.eventually ordB₁] with a ha hb hr hord
    have e₁ : transverseCenter (Fin.castAdd K (Fin.last n))
        ((H₁.subsequence sel strict).endpoint.inputAt H'.endpoint S.earlier
          (H'.endpoint.anchors.point a)) =
        transverseCenter (Fin.castAdd K (Fin.last n))
          ((reindex B₁ sel strict).point
            ((H₁.subsequence sel strict).endpoint.indexAt H'.endpoint S.earlier a)) :=
      transverseCenter_eq_of (fun j => (lower _ j).trans (ha.1 j))
        (fun i => (freeΦ _ i).trans (ha.2.1 i))
    have mem : transverseCenter (Fin.castAdd K (Fin.last n))
        ((reindex B₁ sel strict).point
          ((H₁.subsequence sel strict).endpoint.indexAt H'.endpoint S.earlier a)) ∈
        (((H₁.subsequence sel strict).packet (.base 0)).get rfl).core.realDomain := by
      obtain ⟨near₁, free₁⟩ := transverseCenter_near center
        ((reindex B₁ sel strict).point
          ((H₁.subsequence sel strict).endpoint.indexAt H'.endpoint S.earlier a)) hr₀ hord
      exact hr _ near₁ free₁
    have e₂ := vW _ mem
    have e₃ : transverseCenter (Fin.castAdd K (Fin.last n))
        ((reindex B₁ sel strict).point
          ((H₁.subsequence sel strict).endpoint.indexAt H'.endpoint S.earlier a)) =
        transverseCenter (Fin.castAdd K (Fin.last n)) (B.point (H.endpoint.indexAt H'.endpoint h a)) :=
      congrArg (transverseCenter (Fin.castAdd K (Fin.last n)))
        (hb.trans (congrArg B.point (index a).symm))
    exact ((congrArg (H₁.value v.formula) e₁).trans e₂).trans (congrArg (H.value w.formula) e₃)
  -- the transverse coordinate of the images is of the size of the scale
  have tb := (H₁.subsequence sel strict).carried_transverse calculus v regs power (u 0)
    ((H₁.subsequence sel strict).endpoint.inputAt H'.endpoint S.earlier)
    H'.endpoint.field.core.realDomain
    H'.endpoint.anchors.point ((H₁.subsequence sel strict).endpoint.indexAt H'.endpoint S.earlier)
    tendS lower freeΦ transverse (fun a => H'.endpoint.anchors.admissible a) carried vanish
  obtain ⟨C, hC⟩ := scale
  have transverseq : ∃ C' : ℝ, ∀ᶠ a in atTop, |H.endpoint.inputAt H'.endpoint h
      (H'.endpoint.anchors.point a) (Fin.castAdd K (Fin.last n))| ≤
        C' * (ρ ∘ H.endpoint.indexAt H'.endpoint h) a := by
    refine ⟨2 * |u 0| * C, ?_⟩
    filter_upwards [tb, widthEq, tendτ.eventually hC] with a ht hwq hc
    have hc' : |H.value w.formula (transverseCenter (Fin.castAdd K (Fin.last n))
        (B.point (H.endpoint.indexAt H'.endpoint h a)))| ^ power ≤
          C * ρ (H.endpoint.indexAt H'.endpoint h a) := by
      rw [index]
      exact hc
    calc |H.endpoint.inputAt H'.endpoint h (H'.endpoint.anchors.point a) (Fin.castAdd K (Fin.last n))|
        = |(H₁.subsequence sel strict).endpoint.inputAt H'.endpoint S.earlier
            (H'.endpoint.anchors.point a) (Fin.castAdd K (Fin.last n))| :=
          congrArg (fun t => |t|) (congrFun (input _) _)
      _ ≤ 2 * |u 0| * |H.value w.formula (transverseCenter (Fin.castAdd K (Fin.last n))
            (B.point (H.endpoint.indexAt H'.endpoint h a)))| ^ power :=
          ht.trans (le_of_eq (congrArg (fun t => 2 * |u 0| * |t| ^ power) hwq))
      _ ≤ 2 * |u 0| * (C * ρ (H.endpoint.indexAt H'.endpoint h a)) :=
          mul_le_mul_of_nonneg_left hc' (by positivity)
      _ = 2 * |u 0| * C * (ρ ∘ H.endpoint.indexAt H'.endpoint h) a := by
          simp only [Function.comp_apply]
          ring
  -- the room about the images
  have roomq := RoomIn.carried (U := (Y 0).core.realDomain) (Y 0).core.real_domain_product
    (Y 0).core.ordinaryDomain_open (Y 0).core.ordinary_contains
    roomσ freeq convq (unitσ.mono fun _ h => ⟨h.1.le, h.2⟩)
  -- the reverse Taylor comparison about the images
  have near₀ := H.reverse_nearIn_at (.base s) rfl (H.positive s)
    (fun a => H.endpoint.inputAt H'.endpoint h (H'.endpoint.anchors.point a)) convq
    (H.endpoint.indexAt H'.endpoint h) tend freeq (Fin.last n) center depth order requested
    hdepth hacc hpw limσ posσ
    (frozenSlice free (fun a => H.endpoint.inputAt H'.endpoint h (H'.endpoint.anchors.point a)))
    (by
      obtain ⟨c₀, hc₀, ev⟩ := roomq
      refine ⟨c₀, hc₀, ev.mono fun a ha z hz => ?_⟩
      show z ∈ (Y s).core.realDomain
      rw [H.slot_domain s]
      exact ha hz)
    transverseq
  -- the coordinate map has derivatives of bounded growth on the new cut balls
  have slotRoom : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ a in atTop,
      ∀ z ∈ region H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
        (frozenSlice free H'.endpoint.anchors.point) c₀ a,
      z ∈ ((H'.packet (.base jv)).get rfl).core.realDomain := by
    obtain ⟨c₀, hc₀, ev⟩ := room'
    refine ⟨c₀, hc₀, ev.mono fun a ha z hz => ?_⟩
    show z ∈ (Y' jv).core.realDomain
    rw [H'.slot_domain jv]
    exact ha hz
  have hv' : GrowIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
      (frozenSlice free H'.endpoint.anchors.point) order 0 (fun _ => (Y' jv).value) :=
    H'.growIn_value (.base jv) rfl (H'.positive jv) order limσ posσ _ slotRoom
  have convA : Tendsto (fun a => H'.endpoint.anchors.point a (Fin.castAdd K (Fin.last n))) atTop
      (𝓝 (Fin.append b u (Fin.last n))) :=
    tendsto_pi_nhds.mp B'.ordinary_converges (Fin.last n)
  have growΦ := growDIn_thickness_map (U := H'.endpoint.field.core.realDomain) order power
    ((H₁.subsequence sel strict).endpoint.inputAt H'.endpoint S.earlier) (Y' jv).value lower freeΦ
    (fun x hx => (transverse x hx).trans (congrArg
      (fun t => t ^ power * x (Fin.castAdd K (Fin.last n))) (stored x hx).symm)) room'
    H'.endpoint.field.core.realDomain_open hv' convA unitσ
  have growΨ : ∀ l, GrowDIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
      (frozenSlice free H'.endpoint.anchors.point) order 0
      (fun _ x => H.endpoint.inputAt H'.endpoint h x l) := by
    intro l
    have e : (fun (_ : ℕ) x => H.endpoint.inputAt H'.endpoint h x l) =
        fun _ x => (H₁.subsequence sel strict).endpoint.inputAt H'.endpoint S.earlier x l :=
      funext fun _ => funext fun x => congrFun (input x) l
    rw [e]
    exact growΦ l
  -- pull the comparison back to the new anchors
  have pulled := NearIn.pullback_carried (a := H'.endpoint.anchors.point)
    (Φ := H.endpoint.inputAt H'.endpoint h) near₀ growΨ one (frozenSlice_convex _ _)
    (Eventually.of_forall fun i => frozenSlice_anchor _ _ i)
    (Eventually.of_forall fun i x hx j =>
      (congrFun (input x) _).trans ((freeΦ x _).trans ((hx j).trans
        ((freeΦ _ _).symm.trans (congrFun (input _) _).symm))))
    le_rfl unitσ
  -- the stored reverse Taylor slot on the new chart
  have hd : (H₁.subsequence sel strict).endpoint.d ≤ H'.endpoint.d :=
    Endpoint.Earlier.d_le S.earlier
  dsimp only [StageHistory.endpoint] at hd
  refine ⟨⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint] at *; omega)⟩, ?_⟩
  exact NearIn.of_room pulled room' H'.endpoint.field.core.realDomain_open
    (f' := fun _ => (Y' ⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint] at *; omega)⟩).value)
    (g' := fun _ x => H.value (.base s) (transverseCenter (Fin.castAdd K (Fin.last n))
      (H.endpoint.inputAt H'.endpoint h x)))
    (fun _ x hx => by
      have e₁ := Endpoint.Earlier.slot S.earlier
        ⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint]; omega)⟩
        ⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint] at *; omega)⟩ rfl x hx
      have e₂ := slotsW s.val s.isLt _ (Endpoint.Earlier.inside S.earlier x hx)
      exact (congrArg (H.value ((PacketFormula.base s).reverseTaylor (Fin.last n) depth))
        (input x)).trans (e₂.symm.trans e₁.symm))
    (fun _ x _ => rfl)
    (unitσ.mono fun _ h => h.1.le)

end StageHistory

#print axioms pickScale_eventually
#print axioms RoomIn.of_pick
#print axioms PacketFormula.Admissible.comp
#print axioms StageHistory.subsequence_inputAt
#print axioms StageHistory.subsequence_indexAt
#print axioms StageHistory.width_regular_subsequence
#print axioms StageHistory.opening_selected

end Hilbert16.CleanRoom
