import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseMonomials
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.RoomRestrict
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StoredOpening
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessAnchored
import Hilbert16.Retest.PrefixSupport
/-! # The opening at the prescribed reference indices

Store the original ordinary inputs and the reverse Taylor polynomials
before selecting the indices of the center calculation. The active
transverse equation and all the stored slots are then read through
the very same history.
Source: `05-elimination.tex:48–58,84–98,233–302,319–332,389–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

/-- A room about points whose free inputs are those of the anchors and
whose ordinary inputs tend to the base lies in every packet restriction. -/
theorem RoomIn.of_restriction_at {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {C D : PacketCore T F n b} (R : PacketRestriction C D) (A : PacketRegimeWitness C)
    (q : ℕ → Space (n + k)) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (conv : ∀ j, Tendsto (fun a => q a (Fin.castAdd k j)) atTop (𝓝 (b j)))
    (free : ∀ᶠ a in atTop, ∀ l, q a (Fin.natAdd n l) = A.point (σ a) (Fin.natAdd n l))
    {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (n + k))}
    (room : RoomIn q ρ power slice C.realDomain) (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn q ρ power slice D.realDomain := by
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨r, hr, box⟩ := room_of_restriction R A 1
  have hc' : 0 < min c (min (r / 2) 1) := lt_min hc (lt_min (half_pos hr) one_pos)
  have ord : ∀ᶠ a in atTop, ∀ j, dist (q a (Fin.castAdd k j)) (b j) < r / 2 :=
    Filter.eventually_all.mpr fun j => Metric.tendsto_nhds.mp (conv j) (r / 2) (half_pos hr)
  refine ⟨min c (min (r / 2) 1), hc', ?_⟩
  filter_upwards [ev, hσ.eventually box, ord, free, unit] with i hi hb ho hf hu z hz
  have hpow : ρ i ^ power ≤ 1 := pow_le_one₀ hu.1 hu.2
  have hpow0 : 0 ≤ ρ i ^ power := pow_nonneg hu.1 _
  have inC : z ∈ C.realDomain := hi (mem_region_of_le hpow0 (min_le_left _ _) hz)
  have hd : dist z (q i) < min (r / 2) 1 := by
    calc dist z (q i) < min c (min (r / 2) 1) * ρ i ^ power := Metric.mem_ball.mp hz.1
      _ ≤ min c (min (r / 2) 1) := mul_le_of_le_one_right hc'.le hpow
      _ ≤ min (r / 2) 1 := min_le_right _ _
  refine hb z inC (fun j => ?_) (fun l => ?_)
  · calc dist (z (Fin.castAdd k j)) (b j)
        ≤ dist (z (Fin.castAdd k j)) (q i (Fin.castAdd k j)) + dist (q i (Fin.castAdd k j)) (b j) :=
          dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt
          ((dist_le_pi_dist z (q i) _).trans (hd.le.trans (min_le_left _ _))) (ho j)
      _ = r := by ring
  · rw [← hf l]
    exact (abs_free_le z _ l).trans (lt_of_lt_of_le hd (min_le_right _ _)).le

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- The opening with the anchors restricted, after the reverse block, to
a subsequence over prescribed indices of the anchors of the start. -/
theorem opening_selected_monomials (calculus : Packages.FormulaPacketClosure source)
    {X : Endpoint source} (V : Segment X H.endpoint H.endpoint)
    (empty : V.changes = [])
    (valid : ∀ (j : ℕ) (c : Change M K), V.changes[j]? = some c → V.validChange j c)
    (depth : ℕ) (w : StageWidth H.endpoint) (hw : w.Regular H.endpoint) (power : ℕ)
    (hp : 0 < power) (u : Space 1) (pick : ℕ → ℕ) (hpick : StrictMono pick)
    {r : ℕ} (γ : Fin r → Space M) (nonneg : ∀ t, 0 ≤ exponentOfCoordinates M (γ t)) :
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
      h.ReverseList (Fin.last n) depth γ ∧
      (∀ x ∈ H'.endpoint.field.core.realDomain,
        H.endpoint.inputAt H'.endpoint h x (Fin.castAdd K (Fin.last n)) =
          H.value w.formula (H.endpoint.inputAt H'.endpoint h x) ^ power *
            x (Fin.castAdd K (Fin.last n))) ∧
      (∀ᶠ i in atTop, B'.point i (Fin.castAdd K (Fin.last n)) = u 0) ∧
      (∃ (Vo : Segment X H.endpoint H'.endpoint) (extra : List (Change H.endpoint.m H.endpoint.k)),
        Vo.retention = V.retention ∧ Vo.clock = V.clock ∧
        (∀ (j : ℕ) (c : Change M K), Vo.changes[j]? = some c → Vo.validChange j c) ∧
        extra.length = r + (n + 1) ∧
        (∀ c ∈ extra, c.Auxiliary) ∧
        Vo.changes = V.changes ++ reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++ extra ++
          [.select, (Change.thickness b u ⟨w.shift (D + 1 + (r + (n + 1))), power, hp⟩ :
            Change H.endpoint.m H.endpoint.k)] ∧ Vo.StoredStart) := by
  obtain ⟨Y₁, B₁, H₁, W₁, rawExtra, hret, hclock, validW, list, hlen, hstore, storedStart, kW, idW,
    ⟨N, hN⟩, reads, v, hv, regv, vW⟩ :=
    H.store_before_thickness calculus V empty valid depth w hw γ nonneg
  let extra : List (Change H.endpoint.m H.endpoint.k) := rawExtra
  have hch : W₁.changes = V.changes ++
      reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++ extra := by
    rw [empty, List.nil_append]
    exact list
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
  obtain ⟨Tag', D', Y', B', H', S, -, -, hS, validS, lower, freeΦ, transverse, -, _, _,
    carried, _⟩ := (H₁.subsequence sel strict).thickness_step_anchored calculus v regs power hp u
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
  have equation : ∀ x ∈ H'.endpoint.field.core.realDomain,
      H.endpoint.inputAt H'.endpoint h x (Fin.castAdd K (Fin.last n)) =
        H.value w.formula (H.endpoint.inputAt H'.endpoint h x) ^ power *
          x (Fin.castAdd K (Fin.last n)) := by
    intro x hx
    rw [input x]
    exact (transverse x hx).trans (congrArg (fun z => z ^ power * x (Fin.castAdd K (Fin.last n)))
      (vW _ (S.earlier.inside x hx)))
  -- the segment of the opening
  have segment : ∃ (Vo : Segment X H.endpoint H'.endpoint) (extra : List (Change H.endpoint.m H.endpoint.k)),
      Vo.retention = V.retention ∧ Vo.clock = V.clock ∧
      (∀ (j : ℕ) (c : Change M K), Vo.changes[j]? = some c → Vo.validChange j c) ∧
      extra.length = r + (n + 1) ∧
      (∀ c ∈ extra, c.Auxiliary) ∧
      Vo.changes = V.changes ++ reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++ extra ++
        [.select, (Change.thickness b u ⟨w.shift (D + 1 + (r + (n + 1))), power, hp⟩ :
          Change H.endpoint.m H.endpoint.k)] ∧ Vo.StoredStart := by
    obtain ⟨Ss, hSs⟩ : ∃ Ss : Segment H₁.endpoint H₁.endpoint (H₁.subsequence sel strict).endpoint,
        Ss.changes = [.select] :=
      ⟨Segment.single hs rfl rfl .select (H₁.subsequence_instructions sel strict).symm, rfl⟩
    have valid₁ := Segment.extend_valid W₁ Ss validW fun j c hc => by
      rw [hSs] at hc
      rcases j with _ | j
      · cases Option.some.inj hc
        trivial
      · simp at hc
    refine ⟨(W₁.extend Ss).extend S, extra, hret, hclock, ?_, hlen, hstore, ?_,
      (storedStart.extend Ss).extend S⟩
    · refine Segment.extend_valid_tail (W₁.extend Ss) S valid₁ fun j c hc =>
        Or.inr ⟨?_, validS j c hc⟩
      have hc' := (congrArg (fun l => l[j]? = some c) hS).mp hc
      rcases j with _ | j
      · exact ⟨_, _, b, u, ⟨v, power, hp⟩, (Option.some.inj hc').symm⟩
      · cases hc'
    · have last : Change.cast (W₁.extend Ss).sameFlag.symm (W₁.extend Ss).sameFree.symm
          (Change.thickness b u ⟨v, power, hp⟩) =
          (Change.thickness b u ⟨w.shift (D + 1 + (r + (n + 1))), power, hp⟩ : Change H.endpoint.m H.endpoint.k) :=
        Change.thickness_congr (by first | omega | (dsimp only [StageHistory.endpoint]; omega))
          b u ⟨v, power, hp⟩ ⟨w.shift (D + 1 + (r + (n + 1))), power, hp⟩ hv rfl
      calc ((W₁.extend Ss).extend S).changes
          = (W₁.extend Ss).changes ++ S.changes.map
              (Change.cast (W₁.extend Ss).sameFlag.symm (W₁.extend Ss).sameFree.symm) :=
            Segment.extend_changes _ S
        _ = (W₁.changes ++ Ss.changes.map (Change.cast W₁.sameFlag.symm W₁.sameFree.symm)) ++
              S.changes.map
                (Change.cast (W₁.extend Ss).sameFlag.symm (W₁.extend Ss).sameFree.symm) :=
            congrArg (· ++ _) (Segment.extend_changes W₁ Ss)
        _ = (V.changes ++ reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++
              extra ++ [Change.cast W₁.sameFlag.symm W₁.sameFree.symm .select]) ++
            [Change.cast (W₁.extend Ss).sameFlag.symm (W₁.extend Ss).sameFree.symm
              (Change.thickness b u ⟨v, power, hp⟩)] :=
            congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) hch (congrArg (List.map _) hSs))
              (congrArg (List.map _) hS)
        _ = V.changes ++ reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++ extra ++
            [.select, (Change.thickness b u ⟨w.shift (D + 1 + (r + (n + 1))), power, hp⟩ :
              Change H.endpoint.m H.endpoint.k)] := by
            rw [last, List.append_assoc]
            rfl
  refine ⟨Tag', D', Y', B', H', h,
    ⟨fun a => (H₁.subsequence sel strict).endpoint.indexAt H'.endpoint S.earlier a + N,
      fun a a' lt => Nat.add_lt_add_right (strictS lt) N, index⟩,
    fun x j => (congrFun (input x) _).trans (lower x j),
    fun x i => (congrFun (input x) _).trans (freeΦ x i), ?_,
    (reads.extend hs).extend S.earlier, equation, carried.mono (fun _ ha => ha.2.2),
    segment⟩
  · filter_upwards [carried, tendS.eventually anchorsS] with a ha hb
    exact ⟨fun j => (ha.1 j).trans ((congrFun hb _).trans
        (congrArg (fun t => B.point t (Fin.castAdd K (Fin.castAdd 1 j))) (index a).symm)),
      fun i => (ha.2.1 i).trans ((congrFun hb _).trans
        (congrArg (fun t => B.point t (Fin.natAdd (n + 1) i)) (index a).symm))⟩
end StageHistory

#print axioms RoomIn.of_restriction_at
#print axioms StageHistory.opening_selected_monomials

end Hilbert16.CleanRoom
