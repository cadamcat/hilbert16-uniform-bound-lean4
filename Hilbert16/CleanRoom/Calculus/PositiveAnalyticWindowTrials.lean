import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.TargetTrials
/-! # Trials through the inputs of an analytic-operation window

The ordinary jets of the reference test at the real column and its complex value at the target are
the data for a trial of the chart. The real references of a carried family identify the background
jets of the trial with the reference backgrounds of the original path.
Source: `04-calculus.tex:46–57,663–709,729–786,795–855`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The ordinary trial strip fits the angular targets once the speeds are large enough.
The threshold uses the actual rates and the common angular width constant. -/
theorem exists_windowTrial_heightGate (A : ControlledPacketTests F b R ι) {height : ℝ}
    (positive : 0 < height) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i sign band z, z ∈ usablePacketBand (A.test i) sign band →
        gate.Ready (A.test i).path z.re → |z.im| ≤ height := by
  let gate : RateThreshold m := ⟨(List.finRange m).map fun j => (.speed j, A.commonBound / height)⟩
  refine ⟨gate, ?_, fun i sign band z usable ready => ?_⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    exact Or.inr (Or.inl ⟨j, rfl⟩)
  let T := A.test i
  have rate : A.commonBound / height ≤ T.path.rate band z.re :=
    ready (.speed band, A.commonBound / height)
      (List.mem_map.mpr ⟨band, List.mem_finRange band, rfl⟩)
  have ratePos : 0 < T.path.rate band z.re :=
    (div_pos A.commonBound_positive positive).trans_le rate
  have width : T.geometry.constant ≤ height * T.path.rate band z.re := by
    rw [mul_comm]
    exact (A.geometry_bound i).trans ((div_le_iff₀ positive).mp rate)
  exact (T.geometry.angular_width sign band z usable.1).trans ((div_le_iff₀ ratePos).mpr width)

/-- At a column strictly past the original cut, the background jets on an earlier prepared path agree with the
chart's background jets along the original ordinary reference. The preparation keeps the free functions and
the reference backgrounds on the forward ray. -/
theorem windowReferenceBackgroundJets (A : ControlledPacketTests F b R ι) (references : FrameReferences C A)
    (i : ι) (P : FreePath F) (free : P.freeLog = (A.test i).path.freeLog)
    (backgrounds : EqOn P.referenceBackground (A.test i).path.referenceBackground
      (Ioi ((A.test i).workingAnchor - R.backstep)))
    {u : ℝ} (past : (A.test i).workingAnchor - R.backstep < u) (l : Fin m) (e : ℕ) :
    realJet e (fun t => (C.realBackgroundFunction (freePathInput P (A.test i).ordinary.real_reference t) l : ℂ)) u =
      realJet e (fun t => (P.referenceBackground t l : ℂ)) u := by
  apply Hilbert16.OneRateLayers.PathSupply.realJet_congr_nhds
  filter_upwards [Ioi_mem_nhds past] with t late
  have point : freePathInput P (A.test i).ordinary.real_reference t = packetRealSourcePath (A.test i) t := by
    simp only [freePathInput, packetRealSourcePath, free]
  rw [point]
  exact congrArg (fun x : Space m => (x l : ℂ)) ((references i t late).2.symm.trans (backgrounds late).symm)

/-- On each bounded window about the original anchors, the target heights and
the positive ordinary jets of the actual references have a common modulus.
Source: `04-calculus.tex:48–57,675–687,746–786`. -/
theorem windowTrial_slow_of_realReference {order J targetOrder : ℕ} {M E : ℝ} {N : Set (Space n)}
    {A : ControlledPacketTests F b R ι} {κ : Type} (data : TargetData C order J M E N A κ)
    (control : OrdinaryTaylorControl A targetOrder) (orders : J + 2 ≤ targetOrder)
    (curve : ∀ a, data.curve a = (A.test (data.member a)).ordinary.real_reference) :
    data.Slow := by
  intro L
  let jets := control.smallJets L
  let height := A.angularHeightModulus
  let modulus : VanishingModulus := {
    value := fun u => height.value u + jets.value u
    nonnegative := fun u => add_nonneg (height.nonnegative u) (jets.nonnegative u)
    tends_zero := by simpa only [add_zero] using height.tends_zero.add jets.tends_zero }
  refine ⟨modulus, fun a close => ⟨?_, ?_⟩⟩
  · exact (A.angular_height_bound (data.member a) (data.sign a) (data.band a) (data.usable a).1).trans
      (le_add_of_nonneg_right (jets.nonnegative _))
  · intro e positive cap j
    have past := (A.test (data.member a)).cut_lt_re_of_mem_room (data.usable a).1
    have real := (A.test (data.member a)).root_ray_of_cut_lt C.firstBand C.firstBand_zero true past
    have h := control.positive_jet_small L (data.member a) j e positive (cap.trans orders)
      (data.point a).re ((A.test (data.member a)).room_ordinary_range real).1 past.le close
    rw [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
    rw [curve a]
    exact h.trans (le_add_of_nonneg_left (height.nonnegative _))

end Hilbert16.CleanRoom.PositiveAnalytic
