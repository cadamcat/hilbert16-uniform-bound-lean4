import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawBoundedRoomRays
import Hilbert16.CleanRoom.Tools.JointLawEarlyTargetStrips
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
import Hilbert16.RequestRooms.AngularRooms
/-! # Positive depth on the real rays of a carried family

A carried family in the angular rooms, whose ordinary values lie in the smaller box of a request, is carried by strip
tests through points just off its real rays to the service of the request, at the columns after the anchors of its paths.
The served tests have positive depth on their real rays and share the free logarithms and the real ordinary references of
the members at the columns. So the depth of the chart at the real inputs of the members is positive at the columns after the anchors of
the paths where one common far threshold is ready.
Source: `02-flags.tex:288–291`; `04-calculus.tex:34–77,223–241,663–713,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Metric Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}

/-- After the common start the real ordinary references of a test lie in the larger ordinary box of its request. -/
theorem real_reference_mem_larger {R : PacketRequest m n k b} (T : PacketTest F n b R) {u : ℝ}
    (started : T.geometry.commonStart < u) : complexify (T.ordinary.real_reference u) ∈ R.ordinary.larger := by
  have here := T.geometry.root_ray ⟨0, T.path.smallestNode.pos⟩ rfl true u
    (by rw [T.geometry.common_start]; exact started)
  have range := T.room_ordinary_range here
  have value := range.2
  rw [T.ordinary.real_agreement u range.1] at value
  exact value

set_option maxHeartbeats 2000000 in
/-- The depth of the chart at the real inputs of a carried family explicit from its cuts, with ordinary values in the
smaller box of a request served in a neighbourhood of its larger box, is positive at the columns after the anchors of
the paths and a fixed distance after the starts, where one common far threshold is ready that distance earlier. The
depth reads only the real input at the column: it is served by strip tests which take the ordinary value of the member
at the column and have no positive jets there, so no slowness of the family is asked.
Source: `02-flags.tex:288–291`;
`04-calculus.tex:34–77,223–241,663–713,795–855`. -/
theorem exists_depthPositiveWith (S : RoomService V near) {depth : RayDepth V.chart}
    (anchors : PacketRegimeWitness C₀) :
    ∃ jets₂ : ℕ, ∀ {jets₁ : ℕ} (W : PacketRequest m n k b),
      ServesRoomsOwn V.chart V.mark V.order V.power near depth jets₁ W → W.ordinary.larger ⊆ near →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ {R₁ : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R₁ ι),
        max (max jets₂ (2 * jets₁ + 2)) 2 ≤ R₁.jetOrder → max (max jets₂ (2 * jets₁ + 2)) 2 ≤ R₁.taylorOrder →
        V.Carries A → (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        R₁.ordinary.larger ⊆ W.ordinary.smaller →
        ∃ Θ : RateThreshold m, CommonFar A Θ ∧ ∀ i u, (A.test i).path.anchor ≤ u →
          (A.test i).geometry.commonStart + c < u → Θ.Ready (A.test i).path (u - c) →
          0 < depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u) := by
  obtain ⟨jets₂, raysW⟩ := roomRaysBounded_of_ordersWith (mark := V.mark) (depth := depth) S.neighbourhood
    (S.slow V.order) V.room anchors
  refine ⟨jets₂, fun {jets₁} W serves within => ?_⟩
  obtain ⟨_side, lead, gap, lead0, gap0, rays⟩ := raysW serves
  refine ⟨gap + 1, by linarith, fun {R₁} {ι} A jetOrder taylorOrder carried explicit inside => ?_⟩
  obtain ⟨back, least, backPos, -, leastPos, make⟩ :=
    exists_targetStrips_room_after b (innerRoom W.ordinary) 0 1 0 one_pos le_rfl
  -- the columns after the starts and the anchors, read at the real ordinary values alone, at heights below a decay
  let κ := {p : ι × ℝ // (A.test p.1).geometry.commonStart < p.2 ∧ (A.test p.1).path.anchor ≤ p.2}
  let decay : VanishingModulus := {
    value := fun u => Real.exp (-u)
    nonnegative := fun _ => (Real.exp_pos _).le
    tends_zero := Real.tendsto_exp_neg_atTop_nhds_zero }
  have lowPos (p : κ) : 0 < min least (decay.value p.1.2) := lt_min leastPos (Real.exp_pos _)
  let height (p : κ) : ℝ := min least (decay.value p.1.2) / 2
  have heightPos (p : κ) : 0 < height p := half_pos (lowPos p)
  have heightLe (p : κ) : |height p| ≤ min least (decay.value p.1.2) :=
    (abs_of_pos (heightPos p)).trans_le (half_le_self (lowPos p).le)
  let vec (p : κ) (e : ℕ) : Space n := if e = 0 then (A.test p.1.1).ordinary.real_reference p.1.2 else 0
  have vecZero (p : κ) : vec p 0 = (A.test p.1.1).ordinary.real_reference p.1.2 := if_pos rfl
  have vecPos (p : κ) {e : ℕ} (positive : 0 < e) : vec p e = 0 := if_neg positive.ne'
  -- the step of the service: one beyond its lead
  have stepPos : 0 < lead + 1 := by linarith
  have shiftPos : 0 < W.backstep + (lead + 1) := add_pos W.backstep_positive stepPos
  obtain ⟨O, -, range, -, stripJets, start, -, -, slowAfterO⟩ := make κ (fun _ => W.backstep + (lead + 1) + gap)
    (fun _ => by linarith) (fun p => ⟨p.1.2, height p⟩) vec
    (fun p => complexify ((A.test p.1.1).ordinary.real_reference p.1.2)) (fun p => (heightPos p).ne')
    (fun p => (heightLe p).trans (min_le_left _ _))
    (fun p => by rw [vecZero]; exact inside (real_reference_mem_larger (A.test p.1.1) p.2.1))
    (fun p e positive _ => by rw [vecPos p positive, norm_zero]; exact zero_le_one)
    (fun p => by
      refine le_of_eq ?_
      rw [zero_mul, norm_eq_zero, sub_eq_zero]
      funext j
      simp [Finset.sum_range_succ, vecZero, vecPos p one_pos, vecPos p two_pos, complexify])
  obtain ⟨afterO, -⟩ := slowAfterO ⟨decay, fun p => ⟨(heightLe p).trans (min_le_right _ _),
    fun e positive _ => by rw [vecPos p positive, norm_zero]; exact decay.nonnegative _⟩⟩
  have slowO := afterO O.start
  -- the service of the family at the points of the columns
  let A' := A.reindex (fun p : κ => p.1.1)
  obtain ⟨far, common, X, D, -, bounded, -⟩ := rays A' ((le_max_left _ _).trans jetOrder)
    ((le_max_left _ _).trans taylorOrder) (fun p => explicit p.1.1) (lead + 1) (by linarith) O
    (closure (innerRoom W.ordinary).larger) (innerRoom W.ordinary).larger_compact_closure
    ((innerRoom_box W.ordinary).trans within) (innerRoom_box W.ordinary) (fun p _ hz => subset_closure (range p hz))
    slowO
  -- a threshold ready a distance before the column makes the served one ready from there on
  obtain ⟨H, commonH, rayReady⟩ := CommonFar.exists_readyRay A (fun e held => common e held)
  refine ⟨H, commonH, fun i u anchorLe late readyH => ?_⟩
  -- the served point at the column, with its lower end half a unit before it and its history one gap earlier
  have cutBefore : (A.test i).workingAnchor - R₁.backstep < u - (gap + 1) := by
    rw [← (A.test i).geometry_backstep]
    linarith
  have readyFrom (t : ℝ) (after : u - (gap + 1) ≤ t) : far.Ready (A.test i).path t :=
    rayReady i (u - (gap + 1)) cutBefore readyH t after
  have started : (A.test i).geometry.commonStart < u := by linarith
  let p : κ := ⟨(i, u), started, anchorLe⟩
  have startO : O.start p = u - back - (W.backstep + (lead + 1) + gap) := start p
  have rayFrom (t : ℝ) (past : u - (gap + 1) < t) :
      (fun j => (Complex.exp ((A'.test p).path.freeLog t j)).re) ∈ V.chart.freeDomain := by
    have h := ((V.chart.real_domain_product _).mp (carried.references i t (cutBefore.trans past)).1).2
    simp only [packetRealSourcePath, Fin.append_right] at h
    exact h
  let rp : RealPoint V.chart A' O far gap := {
    member := p
    time := u
    lower := u - 1 / 2
    before := by linarith
    cut := by change (A.test i).workingAnchor - R₁.backstep ≤ u - 1 / 2; linarith
    started := by rw [startO]; linarith [W.backstep_positive]
    ray := fun t past => rayFrom t (by linarith)
    ready := readyFrom u (by linarith)
    early_cut := by change (A.test i).workingAnchor - R₁.backstep < u - 1 / 2 - gap; linarith
    early_started := by rw [startO]; linarith [W.backstep_positive]
    early_ray := fun t past => rayFrom t (by linarith)
    early_ready := readyFrom _ (by linarith) }
  let ap : AnchoredPoint V.chart A' O far gap (W.backstep + (lead + 1)) := ⟨rp, anchorLe, by
    change O.start p ≤ u - (W.backstep + (lead + 1))
    rw [startO]
    linarith⟩
  have positive := bounded.positive ap u (X.before ap)
  have free : (X.actual.test ap).path.freeLog = (A.test i).path.freeLog := X.free_log ap
  have source : packetRealSourcePath (X.actual.test ap) u = packetRealSourcePath (A.test i) u := by
    unfold packetRealSourcePath
    rw [free]
    congr 1
    funext j
    rw [X.ordinary ap, O.test_reference]
    have h := stripJets p 0 le_rfl j
    rw [vecZero, Hilbert16.ImplicitRoots.realJet_ofReal] at h
    simp only [iteratedDeriv_zero, Complex.ofReal_inj] at h
    exact h
  rw [source, free] at positive
  exact positive

/-- The depth of the chart at the real inputs of a carried family explicit from its cuts, with ordinary values in the
smaller box of a request served in a neighbourhood of its larger box, is positive at the columns after the anchors of
the paths and a fixed distance after the starts, where one common far threshold is ready that distance earlier, at some
number of jets. Source: `02-flags.tex:288–291`;
`04-calculus.tex:34–77,223–241,663–713,795–855`. -/
theorem exists_depthPositive (S : RoomService V near) {depth : RayDepth V.chart}
    {ceiling : ℕ → Fin m → ℝ}
    (serve : ∀ W : PacketRequest m n k b, BelowCeilings ceiling W →
      ServesRoomsIn V.chart V.mark V.order V.power near depth W) (anchors : PacketRegimeWitness C₀)
    (W : PacketRequest m n k b) (within : W.ordinary.larger ⊆ near) (below : BelowCeilings ceiling W) :
    ∃ (jets : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ {R₁ : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R₁ ι),
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → V.Carries A →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      R₁.ordinary.larger ⊆ W.ordinary.smaller → ∃ Θ : RateThreshold m, CommonFar A Θ ∧ ∀ i u, (A.test i).path.anchor ≤ u →
        (A.test i).geometry.commonStart + c < u → Θ.Ready (A.test i).path (u - c) →
        0 < depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u) := by
  obtain ⟨side₀, lead₀, jets₁, lead0, families⟩ := serve _ below
  obtain ⟨jets₂, positive⟩ := exists_depthPositiveWith S (depth := depth) anchors
  obtain ⟨c, c0, rest⟩ := positive (jets₁ := jets₁) W ⟨side₀, lead₀, lead0, families⟩ within
  exact ⟨max (max jets₂ (2 * jets₁ + 2)) 2, c, c0, rest⟩

#print axioms exists_depthPositiveWith
#print axioms exists_depthPositive

end Hilbert16.CleanRoom.JointGrowth
