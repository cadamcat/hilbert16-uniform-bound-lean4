import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.FarFamily
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.HolomorphicDetermination
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.RealPathInput
import Hilbert16.CleanRoom.Calculus.RealRays
import Hilbert16.CleanRoom.Calculus.RecedingFarFamily
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SquareRealReads
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalModels.RealFactorCharts
/-! # A scalar over the whole far region

A chart whose free room contains a far region serves its frame along controlled families through all far
points. The angular law of a scalar with this frame therefore reads its root raw at the real determination
of every far point: the ordinary jets are close to those of the limiting coefficient, and the jets with a
free derivative are smaller than every power of the earliest free scale in them.
Source: `04-calculus.tex:46–77,197–241,494–605,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.TerminalModels
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {D K : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The zero-prefix label of the first band is the root label. -/
theorem firstBand_label (D : PacketCore Tag F n b) :
    (⟨D.firstBand.castSucc, 0⟩ : PacketLabel m) = PacketLabel.root m := by
  have h : D.firstBand.castSucc = 0 := Fin.ext D.firstBand_zero
  have move : ∀ i : Fin (m + 1), i = 0 → (⟨i, 0⟩ : PacketLabel m) = ⟨0, 0⟩ := by
    rintro i rfl
    rfl
  rw [move _ h]
  refine congrArg (Sigma.mk (0 : Fin (m + 1))) ?_
  funext i
  exact i.elim0

/-- The estimates of the root raw of an atlas at one real point: bounded ordinary jets, close to those of the
limiting coefficient, and jets with a free derivative smaller than a power of its earliest free scale.
Source: `04-calculus.tex:494–605`. -/
structure FarRead (K : PacketAtlas Tag F n b) (R : PacketRequest m n k b) (M weight ε : ℝ) (sign : Bool) (tag : Tag)
    (v : Space n) (p : Space k) (r : RepresentativeAt (K.raw sign (PacketLabel.root m)) tag
      (Blueprint.complexify (Fin.append v p))) : Prop where
  ordinary : ∀ word ∈ R.derivatives, OrdinaryDerivativeWord word →
    ‖complexIndependentJet word ((K.raw sign (PacketLabel.root m)).value r.representative)
        (Blueprint.complexify (Fin.append v p))‖ ≤ M
  close : ∀ word ∈ R.derivatives, OrdinaryDerivativeWord word →
    ‖complexIndependentJet word ((K.raw sign (PacketLabel.root m)).value r.representative)
        (Blueprint.complexify (Fin.append v p)) -
      complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value)
        (Blueprint.complexify (Fin.append v p))‖ ≤ ε
  free : ∀ word ∈ R.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
    Real.exp (weight * Real.log (p l)) *
      ‖complexIndependentJet word ((K.raw sign (PacketLabel.root m)).value r.representative)
        (Blueprint.complexify (Fin.append v p))‖ ≤ ε

/-- The jets of a lifted function do not depend on the representative with a given tag.
Source: `04-calculus.tex:95–109`. -/
theorem representative_jet_eq {d : ℕ} {g : LiftedFunction Tag d} {tag : Tag} {Y : ComplexSpace d}
    (r s : RepresentativeAt g tag Y) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (g.value r.representative) Y = complexIndependentJet word (g.value s.representative) Y := by
  have germ : g.value r.representative =ᶠ[𝓝 Y] g.value s.representative := by
    filter_upwards [(g.domain_open _).mem_nhds r.contains, (g.domain_open _).mem_nhds s.contains] with y h₁ h₂
    exact g.overlap _ _ (r.same_lift.trans s.same_lift.symm) ⟨h₁, h₂⟩
  exact (complexIndependentJet_eventuallyEq germ word).self_of_nhds

private theorem FarRead.of_band {R : PacketRequest m n k b} {M weight ε : ℝ} {sign : Bool} {j : Fin m} {tag tag' : Tag}
    {Y : ComplexSpace (n + k)} {logs : Fin k → ℝ} {v : Space n} {p : Space k}
    (label : (⟨j.castSucc, 0⟩ : PacketLabel m) = PacketLabel.root m) (low : j.val = 0) (tags : tag = tag')
    (point : Y = Blueprint.complexify (Fin.append v p)) (scales : ∀ l, logs l = Real.log (p l))
    (r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) tag Y) (read : BandRead K R M weight ε logs r) :
    ∃ r' : RepresentativeAt (K.raw sign (PacketLabel.root m)) tag' (Blueprint.complexify (Fin.append v p)),
      FarRead K.toPacketAtlas R M weight ε sign tag' v p r' := by
  subst point tags
  obtain ⟨ordinary, close, free⟩ := read
  rw [funext scales] at free
  revert r
  rw [label]
  intro r ordinary close free
  exact ⟨r, ordinary, close, fun word mem l first => free word mem l first (Fin.le_def.mpr (by omega))⟩

/-- An atlas is read over whole far regions at the real determination of a chart: one neighbourhood and one
bound serve all powers and errors. Source: `04-calculus.tex:46–77,197–241,494–605,675–687`. -/
def AtlasFarReads (D : PacketCore Tag F n b) (K : PacketAtlas Tag F n b) : Prop :=
  ∀ R : PacketRequest m n k b, OrdinaryRequirementsAtGerm R →
    ∃ (N : Set (Space n)) (M : ℝ), IsOpen N ∧ b ∈ N ∧ 0 < M ∧ ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ v ∈ N,
      ∀ p ∈ farFree F T, ∀ sign, ∃ r : RepresentativeAt (K.raw sign (PacketLabel.root m))
        (D.realLift (Fin.append v p)) (Blueprint.complexify (Fin.append v p)), FarRead K R M weight ε sign _ v p r

/-- The served families over the real rays of every family with strips in one neighbourhood, with their starts.
Source: `04-calculus.tex:46–77,663–694,795–855`. -/
def RealRaysIn (D : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ)
    (W : PacketRequest m n k b) (near : Set (ComplexSpace n)) (jets : ℕ) (gap : ℝ) : Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι),
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
    ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
      box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
      O.SlowAfter O.start →
      ∃ far : RateThreshold m, CommonFar A far ∧ ∃ S : RealRays D mark W A O far gap, ChartCarries D power S.actual ∧
        S.Starts

/-- Strip tests through the real points of one neighbourhood at given times, in one box, with one backstep, slow from
every start on. Source: `04-calculus.tex:46–57,660–664,695–786`. -/
def PointStripsIn (b : Space n) (box : Set (ComplexSpace n)) (N : Set (Space n)) (back : ℝ) : Prop :=
  ∀ (κ : Type) (time : κ → ℝ) (v : κ → Space n), (∀ a, v a ∈ N) → ∃ O : StripTests n b κ,
    (∀ a, MapsTo (O.value a) (interpolationStrip O.width) box) ∧ (∀ a, O.reference a (time a) = v a) ∧
    (∀ a, O.start a = time a - back) ∧ ∀ start : κ → ℝ, O.SlowAfter start

/-- Read the first band on the literal working cut of a prepared family.
The physical lead is fixed before the family, and one bound serves the
family at every accuracy.
Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
def PreparedFirstBandReadsAt (K D : PacketCore Tag F n b)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ)
    (R W : PacketRequest m n k b) (reserve : ℝ) (reserve0 : 0 ≤ reserve) : Prop :=
  let reference := W.familyAdmission reserve reserve0
  let fit := W.refines_familyAdmission reserve0
  ∀ hard : FamilyControls m, ∃ lead : ℝ → ℝ → ℝ, (∀ weight ε, 0 ≤ lead weight ε) ∧
    ∀ {ι : Type} (B : ControlledPacketTests F b reference ι),
      let A := B.weaken fit rfl
      ∀ seed : ∀ i, PacketFlagEvaluation K (A.test i), B.WithinControls hard →
        Nonempty (OrdinaryTaylorControl B reference.taylorOrder) → ChartCarries D power B →
        (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
        ∃ M : ℝ, 0 < M ∧ ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i sign (t : ℝ), ClearPoint (A.test i) sign D.firstBand (t : ℂ) →
            (A.test i).workingAnchor - W.backstep + lead weight ε < t → ForwardTarget A far i (t : ℂ) →
            ∃ r : RepresentativeAt (K.raw sign ⟨D.firstBand.castSucc, 0⟩)
                ((seed i).lift sign D.firstBand) ((A.test i).input (t : ℂ)),
              BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) t) r

/-- Receding real rays read the first-band estimates at the prescribed
real points along a subsequence.
Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
theorem farSequenceReads_on_preparedFirstBand
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} (anchors : PacketRegimeWitness C₀)
    {T₀ : ℝ} (nonneg : 0 ≤ T₀) (wide : farFree F T₀ ⊆ D.freeDomain)
    (background : K.background = D.background) (logarithm : K.logarithm = D.logarithm)
    (R W : PacketRequest m n k b) {reserve : ℝ} (reserve0 : 0 ≤ reserve)
    (reads : PreparedFirstBandReadsAt K D mark power R W reserve reserve0)
    {near : Set (ComplexSpace n)} {jets : ℕ} {gap : ℝ} (gap0 : 0 ≤ gap) :
    let reference := W.familyAdmission reserve reserve0
    ∀ (families : RealRaysIn D mark power reference near jets gap) {box : Set (ComplexSpace n)} {N : Set (Space n)},
      IsCompact box → box ⊆ near ∩ W.ordinary.larger → PointStripsIn b box N (W.backstep / 4) →
    ∀ (v : ℕ → Space n) (p : ℕ → Space k) (sign : ℕ → Bool),
      (∀ q, v q ∈ N) → (∀ q : ℕ, p q ∈ farFree F q) → ∃ M : ℝ, 0 < M ∧ ∀ weight ε : ℝ, 0 < ε → ∃ᶠ q in atTop,
        ∃ r : RepresentativeAt (K.raw (sign q) (PacketLabel.root m)) (D.realLift (Fin.append (v q) (p q)))
          (Blueprint.complexify (Fin.append (v q) (p q))), FarRead K.toPacketAtlas R M weight ε (sign q) _ (v q) (p q) r := by
  intro reference families box N compact fit strips v p sign hv hp
  have refines : W.Refines reference := W.refines_familyAdmission reserve0
  have quarter : 0 < W.backstep / 4 := by linarith [W.backstep_positive]
  let R₁ : PacketRequest m n k b := { W with
    jetOrder := jets
    taylorOrder := jets
    backstep := W.backstep / 2
    backstep_positive := by linarith [W.backstep_positive] }
  have hm : 0 < m := D.firstBand.pos
  obtain ⟨X⟩ := exists_recedingFarFamily anchors.flag_saturated hm R₁ tendsto_natCast_atTop_atTop hp
  let A := X.family
  -- one member for every whole number of units by which its served test starts before the point
  let A₂ := A.reindex (Prod.fst : ℕ × ℕ → ℕ)
  let time (qs : ℕ × ℕ) : ℝ := (A.test qs.1).path.anchor + X.lead qs.1
  obtain ⟨O₀, range, value, -, flat⟩ := strips (ℕ × ℕ) time (fun qs => v (X.point qs.1)) fun qs => hv _
  let O := O₀.withStart fun qs => time qs - qs.2 - 2 - gap
  obtain ⟨far₀, common₀, S₀, carried₀, starts₀⟩ := families A₂ le_rfl le_rfl
    (by change W.backstep / 2 < W.backstep + reserve; linarith [W.backstep_positive])
    (fun qs => X.explicit qs.1) O box
    compact (fit.trans inter_subset_left) (fit.trans inter_subset_right) range
    (flat O.start)
  -- the consecutive floor on the served rays is read from one threshold on the members
  have shape : LeftSlack.BlockShape F := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  have boundA (a : RealPoint D A₂ O far₀ gap) (u : ℝ) (j : Fin m)
      (past : ((A₂.reindex (RealPoint.member : RealPoint D A₂ O far₀ gap → ℕ × ℕ)).test a).geometry.commonStart < u) :
      |((A₂.reindex (RealPoint.member : RealPoint D A₂ O far₀ gap → ℕ × ℕ)).test a).path.referenceBackground u j| ≤
        max A₂.commonBound S₀.actual.commonBound := by
    change (A₂.test a.member).geometry.commonStart < u at past
    rw [(A₂.test a.member).geometry_backstep] at past
    have h := reference_jet_le A₂ a.member past j (a := 0) (Nat.zero_le _)
    change ‖((A₂.test a.member).path.referenceBackground u j : ℂ)‖ ≤ A₂.commonBound at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have boundS (a : RealPoint D A₂ O far₀ gap) (u : ℝ) (j : Fin m) (past : (S₀.actual.test a).geometry.commonStart < u) :
      |(S₀.actual.test a).path.referenceBackground u j| ≤ max A₂.commonBound S₀.actual.commonBound := by
    rw [(S₀.actual.test a).geometry_backstep] at past
    have h := reference_jet_le S₀.actual a past j (a := 0) (Nat.zero_le _)
    change ‖((S₀.actual.test a).path.referenceBackground u j : ℂ)‖ ≤ S₀.actual.commonBound at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_max_right _ _)
  obtain ⟨floorH, commonFloorH, floorS⟩ := LeftSlack.far_reads
    (A := A₂.reindex (RealPoint.member : RealPoint D A₂ O far₀ gap → ℕ × ℕ)) (A' := S₀.actual) shape
    S₀.free_log boundA boundS (LeftSlack.consecutiveFloor m) LeftSlack.consecutiveFloor_rateGap
  obtain ⟨ray, commonRay, rayReady⟩ := CommonFar.exists_readyRay A₂ (far := floorH) commonFloorH
  -- the served rays at the points where the ray of the floor is ready a history before them
  let far : RateThreshold m := ⟨far₀.comparisons ++ ray.comparisons⟩
  have lessR : ∀ e ∈ far₀.comparisons, e ∈ far.comparisons := fun e he => List.mem_append_left _ he
  have common : CommonFar A₂ far := common₀.append commonRay
  let S := S₀.weaken lessR
  have carried : ChartCarries D power S.actual :=
    ⟨fun a => carried₀.tuned (RealPoint.weaken lessR a), fun a => carried₀.side_power (RealPoint.weaken lessR a),
      fun a => carried₀.references (RealPoint.weaken lessR a), S.taylor⟩
  have starts : S.Starts := fun a => starts₀ (RealPoint.weaken lessR a)
  have floor : FloorAfterStarts S.actual := fun a v past => by
    have started : a.lower ≤ (S₀.actual.test (RealPoint.weaken lessR a)).geometry.commonStart :=
      S₀.started (RealPoint.weaken lessR a)
    change (S₀.actual.test (RealPoint.weaken lessR a)).geometry.commonStart < v at past
    have early : ray.Ready (A₂.test a.member).path (a.lower - gap) :=
      fun e he => a.early_ready e (List.mem_append_right _ he)
    have cutLt := a.early_cut
    refine floorS (RealPoint.weaken lessR a) v ?_ past
      (rayReady a.member _ a.early_cut early v (by linarith))
    change (A₂.test a.member).geometry.commonStart < v
    rw [(A₂.test a.member).geometry_backstep]
    linarith
  let reading := S.actual.weaken refines rfl
  have cutLater (a : RealPoint D A₂ O far gap) :
      (S.actual.test a).workingAnchor - reference.backstep ≤ (reading.test a).workingAnchor - W.backstep :=
    sub_le_sub_left (le_add_of_nonneg_right reserve0) _
  let seed (a : RealPoint D A₂ O far gap) : PacketFlagEvaluation K (reading.test a) :=
    let source : PacketFlagEvaluation K (S.actual.test a) :=
      Seed.onFrame background logarithm (S.seed a) ((S.seed a).lift true D.firstBand)
    JointGrowth.weakenFlag source refines
  obtain ⟨controls, within⟩ := Hilbert16.Blueprint.ControlledPacketTests.exists_controls S.angular
    (S.slowForward (start := O.start) (flat O.start) fun _ => le_rfl) (S.explicitAll fun qs => X.explicit qs.1) floor
    S.buffers S.taylor
  obtain ⟨lead, lead0, use⟩ := reads controls
  obtain ⟨M, positive, final⟩ := use S.actual seed within S.taylor carried
    (fun a => (S.lifts a).trans (congrArg mark (S.free_log a)).symm)
  refine ⟨M, positive, fun weight ε hε => ?_⟩
  obtain ⟨late, commonLate, read⟩ := final weight ε hε
  obtain ⟨late', commonLate', target⟩ := S.targets commonLate
  let shift : ℕ := ⌈lead weight ε + reserve⌉₊ + 1
  -- the late members of the family serve their points
  suffices placed : ∀ᶠ q in atTop, ∃ r : RepresentativeAt (K.raw (sign (X.point q)) (PacketLabel.root m))
      (D.realLift (Fin.append (v (X.point q)) (p (X.point q))))
      (Blueprint.complexify (Fin.append (v (X.point q)) (p (X.point q)))),
      FarRead K.toPacketAtlas R M weight ε (sign (X.point q)) _ (v (X.point q)) (p (X.point q)) r by
    rw [frequently_atTop]
    intro first
    obtain ⟨q₀, all⟩ := eventually_atTop.mp placed
    exact ⟨X.point (max q₀ first), (le_max_right q₀ first).trans (X.point_mono.id_le _), all _ (le_max_left _ _)⟩
  filter_upwards [X.ready far common, X.ready late' commonLate', X.region T₀ nonneg,
    X.lead_large.eventually (eventually_ge_atTop ((shift : ℝ) + gap + 3))] with q ready readyLate ray big
  have anchored := X.anchored q
  have cut : (A.test q).workingAnchor - R₁.backstep = (A.test q).path.anchor - W.backstep / 2 := by
    change (X.family.test q).workingAnchor - W.backstep / 2 = _
    rw [anchored]
  let qs : ℕ × ℕ := (q, shift)
  have timeAt : time qs = (A.test q).path.anchor + X.lead q := rfl
  have shift0 : (0 : ℝ) ≤ shift := Nat.cast_nonneg _
  have below : (A.test q).workingAnchor - R₁.backstep < time qs - shift - 3 - gap := by rw [cut, timeAt]; linarith
  have history : (A.test q).workingAnchor - R₁.backstep < time qs - shift - 2 - gap := by linarith
  have past : (A.test q).workingAnchor - R₁.backstep < time qs - shift - 2 := by linarith
  have pastTime : (A.test q).workingAnchor - R₁.backstep < time qs := by linarith
  let a : RealPoint D A₂ O far gap := {
    member := qs
    time := time qs
    lower := time qs - shift - 2
    before := by linarith
    cut := past.le
    started := sub_le_self _ gap0
    ray := fun t ht => wide (ray t (by linarith))
    ready := ready _ pastTime
    early_cut := history
    early_started := le_rfl
    early_ray := fun t ht => wide (ray t (by linarith))
    early_ready := ready _ history }
  have early : (S.actual.test a).geometry.commonStart ≤ a.lower + 1 := starts a
  have leadLe : lead weight ε + reserve ≤ (shift : ℝ) - 1 := by
    have := Nat.le_ceil (lead weight ε + reserve)
    change lead weight ε + reserve ≤ ((⌈lead weight ε + reserve⌉₊ + 1 : ℕ) : ℝ) - 1
    push_cast
    linarith
  have timeRe : ((a.time : ℝ) : ℂ).re = a.time := Complex.ofReal_re _
  have leadOk : (reading.test a).workingAnchor - W.backstep + lead weight ε < ((a.time : ℝ) : ℂ).re := by
    rw [timeRe]
    change (S.actual.test a).workingAnchor - W.backstep + lead weight ε < time qs
    rw [(S.actual.test a).geometry_backstep] at early
    change (S.actual.test a).workingAnchor - (W.backstep + reserve) ≤ time qs - shift - 2 + 1 at early
    linarith
  have after : (reading.test a).workingAnchor - W.backstep < a.time := by
    rw [timeRe] at leadOk
    linarith [lead0 weight ε]
  have afterReference := (cutLater a).trans_lt after
  have clear : ClearPoint (reading.test a) (sign (X.point q)) D.firstBand (a.time : ℂ) := by
    have present := S.usable a (sign (X.point q))
    have domain := (S.actual.test a).mem_weaken_domain refines present.1 (by rwa [timeRe])
    exact ⟨by rwa [timeRe], by simp [signedHeight], ⟨domain, present.2⟩,
      fun h => absurd D.firstBand_zero (by omega)⟩
  have reaches : ForwardTarget reading late a (a.time : ℂ) := by
    have original := target a (readyLate _ pastTime)
    exact ⟨by simpa only [timeRe] using after.le, original.2.1, original.2.2⟩
  obtain ⟨r, here⟩ := read a (sign (X.point q)) a.time clear (timeRe ▸ leadOk) reaches
  -- the input of the served test at the column is the given real point
  have real : freePathInput (A.test q).path (O.reference qs) a.time =
      Fin.append (v (X.point q)) (p (X.point q)) := by
    change Fin.append (O₀.reference qs ((A.test q).path.anchor + X.lead q))
      (pathFreePoint (A.test q).path ((A.test q).path.anchor + X.lead q)) = _
    rw [value qs, X.hits]
  have input : (S.actual.test a).input (a.time : ℂ) =
      Blueprint.complexify (Fin.append (v (X.point q)) (p (X.point q))) := by
    have placed : (a.time : ℂ) ∈ (S.actual.test a).ordinary.domain := by
      rw [S.ordinary, O.test_domain]
      exact real_mem_interpolationStrip O.width_positive _
    have begun : (S.actual.test a).path.start < a.time := (S.actual.test a).path_backstep.trans_lt afterReference
    rw [realPathInput_eq_of_domains _ placed begun, S.input a]
    change complexifyLinear (n + k) (freePathInput (A.test q).path (O.reference qs) a.time) = _
    rw [real]
    rfl
  have tag : (seed a).lift (sign (X.point q)) D.firstBand =
      D.realLift (Fin.append (v (X.point q)) (p (X.point q))) := by
    have h := S.real_lift a (sign (X.point q)) a.time afterReference
    rw [S.input a] at h
    change (S.seed a).lift _ D.firstBand = _
    rw [h]
    exact congrArg D.realLift real
  have logs (l : Fin k) : (S.actual.test a).path.referenceLog (F.freeNode l) ((a.time : ℝ) : ℂ).re =
      Real.log (p (X.point q) l) := by
    rw [timeRe, S.free_reference a l]
    have h := congrFun (X.hits q) l
    have begun : (A.test q).path.start < (A.test q).path.anchor + X.lead q := by
      linarith [(A.test q).path.anchor_after_start]
    rw [pathFreePoint_eq _ begun] at h
    rw [← h, Real.log_exp]
    rfl
  exact FarRead.of_band (firstBand_label D) D.firstBand_zero tag input logs r here

/-- Along any sequence of points of the far regions with growing levels, a scalar read on the families of one working
request, over a chart which serves that request in one neighbourhood, has one bound, and its errors are as small as
wanted at infinitely many of the points. The points are read a growing time after the anchors of the family, by served
tests which start a whole number of units before them, beyond the lead of the read.
Source: `04-calculus.tex:46–77,197–241,494–605,675–687`. -/
theorem farSequenceReads_at {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} (anchors : PacketRegimeWitness C₀)
    {T₀ : ℝ} (nonneg : 0 ≤ T₀) (wide : farFree F T₀ ⊆ D.freeDomain)
    (background : K.background = D.background) (logarithm : K.logarithm = D.logarithm)
    (R : PacketRequest m n k b) (datum : PacketData K) (prepared : PacketRequest m n k b)
    (carrier : CarriedOn datum D power) (reads : AdmittedAngularBandReadsAt K datum mark R prepared)
    {near : Set (ComplexSpace n)} {jets : ℕ} {gap : ℝ} (gap0 : 0 ≤ gap) :
    let W := (datum.plan prepared).working
    let reference := W.familyAdmission (datum.familyReserve prepared) (datum.familyReserve_nonnegative prepared)
    ∀ (families : RealRaysIn D mark power reference near jets gap) {box : Set (ComplexSpace n)} {N : Set (Space n)},
      IsCompact box → box ⊆ near ∩ W.ordinary.larger → PointStripsIn b box N (W.backstep / 4) →
    ∀ (v : ℕ → Space n) (p : ℕ → Space k) (sign : ℕ → Bool),
      (∀ q, v q ∈ N) → (∀ q : ℕ, p q ∈ farFree F q) → ∃ M : ℝ, 0 < M ∧ ∀ weight ε : ℝ, 0 < ε → ∃ᶠ q in atTop,
        ∃ r : RepresentativeAt (K.raw (sign q) (PacketLabel.root m)) (D.realLift (Fin.append (v q) (p q)))
          (Blueprint.complexify (Fin.append (v q) (p q))), FarRead K.toPacketAtlas R M weight ε (sign q) _ (v q) (p q) r := by
  let W := (datum.plan prepared).working
  let reserve := datum.familyReserve prepared
  have reserve0 : 0 ≤ reserve := datum.familyReserve_nonnegative prepared
  have first : PreparedFirstBandReadsAt K D mark power R W reserve reserve0 := by
    intro hard
    obtain ⟨M, _, lead, positive, _, lead0, serve⟩ := reads hard
    refine ⟨lead, lead0, ?_⟩
    intro ι B
    dsimp only
    intro seed within taylor carries marks
    refine ⟨M, positive, fun weight ε ε0 => ?_⟩
    obtain ⟨far, common, read⟩ := serve B seed within taylor (carrier.carries carries) marks weight ε ε0
    refine ⟨far, common, fun i sign t clear after target => ?_⟩
    obtain ⟨rep, band, _⟩ := read i sign D.firstBand (t : ℂ) clear
      (by simpa only [Complex.ofReal_re] using after) target
    exact ⟨rep, band⟩
  exact farSequenceReads_on_preparedFirstBand anchors nonneg wide background logarithm R W reserve0 first gap0

/-- Along any sequence of points of the far regions with growing levels, a scalar with the frame of a served
chart has one bound, and its errors are as small as wanted at infinitely many of the points.
Source: `04-calculus.tex:46–77,197–241,494–605,675–687`. -/
theorem AngularChartLaw.farSequenceReads {power : ℝ} (law : AngularChartLaw K D power mark)
    {order : ℕ} (large : 2 < power) (serve : ServesFrame D mark order power)
    (slow : SlowBackgrounds D) (anchors : PacketRegimeWitness C₀) {T₀ : ℝ} (nonneg : 0 ≤ T₀) (wide : farFree F T₀ ⊆ D.freeDomain)
    (background : K.background = D.background) (logarithm : K.logarithm = D.logarithm)
    (R : PacketRequest m n k b) (germ : OrdinaryRequirementsAtGerm R) :
    ∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧ ∀ (v : ℕ → Space n) (p : ℕ → Space k) (sign : ℕ → Bool),
      (∀ q, v q ∈ N) → (∀ q : ℕ, p q ∈ farFree F q) → ∃ M : ℝ, 0 < M ∧ ∀ weight ε : ℝ, 0 < ε → ∃ᶠ q in atTop,
        ∃ r : RepresentativeAt (K.raw (sign q) (PacketLabel.root m)) (D.realLift (Fin.append (v q) (p q)))
          (Blueprint.complexify (Fin.append (v q) (p q))), FarRead K.toPacketAtlas R M weight ε (sign q) _ (v q) (p q) r := by
  obtain ⟨bound, first⟩ := law.firstReads R germ
  obtain ⟨datum, prepared, jet, taylor, _, into, carrier, reads⟩ :=
    first (serve.ceiling bound) (serve.ceiling_positive bound)
  let W := (datum.plan prepared).working
  let reference := W.familyAdmission (datum.familyReserve prepared) (datum.familyReserve_nonnegative prepared)
  obtain ⟨near, jets, gap, room, gap0, families⟩ :=
    ServesFrame.startingRays large serve slow anchors bound reference jet taylor
    fun j => (into.2.2.2.2.2.1 j).trans (min_le_right _ _)
  have quarter : 0 < W.backstep / 4 := by linarith [W.backstep_positive]
  obtain ⟨box, N, compact, fit, opened, inside, strips⟩ :=
    exists_pointStrips_slow b (room.opened.inter W.ordinary.larger_open)
      ⟨room.contains, W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ)⟩
  exact ⟨N, opened, inside, farSequenceReads_at anchors nonneg wide background logarithm R datum prepared carrier reads gap0 families compact fit
    (strips _ quarter)⟩

/-- A scalar with one bound and errors as small as wanted infinitely often along every far sequence in one
neighbourhood is read over whole far regions with one bound. Source: `04-calculus.tex:46–77,197–241,494–605,675–687`. -/
theorem farReads_of_along {R : PacketRequest m n k b} {N : Set (Space n)}
    (along : ∀ (v : ℕ → Space n) (p : ℕ → Space k) (sign : ℕ → Bool),
      (∀ q, v q ∈ N) → (∀ q : ℕ, p q ∈ farFree F q) → ∃ M : ℝ, 0 < M ∧ ∀ weight ε : ℝ, 0 < ε → ∃ᶠ q in atTop,
        ∃ r : RepresentativeAt (K.raw (sign q) (PacketLabel.root m)) (D.realLift (Fin.append (v q) (p q)))
          (Blueprint.complexify (Fin.append (v q) (p q))), FarRead K.toPacketAtlas R M weight ε (sign q) _ (v q) (p q) r) :
    ∃ M : ℝ, 0 < M ∧ ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ v ∈ N,
      ∀ p ∈ farFree F T, ∀ sign, ∃ r : RepresentativeAt (K.raw sign (PacketLabel.root m))
        (D.realLift (Fin.append v p)) (Blueprint.complexify (Fin.append v p)), FarRead K.toPacketAtlas R M weight ε sign _ v p r := by
  -- one bound on one far region
  have bounded : ∃ M T : ℝ, 0 < M ∧ 0 ≤ T ∧ ∀ v ∈ N, ∀ p ∈ farFree F T, ∀ sign,
      ∃ r : RepresentativeAt (K.raw sign (PacketLabel.root m)) (D.realLift (Fin.append v p))
        (Blueprint.complexify (Fin.append v p)), ∀ word ∈ R.derivatives, OrdinaryDerivativeWord word →
          ‖complexIndependentJet word ((K.raw sign (PacketLabel.root m)).value r.representative)
            (Blueprint.complexify (Fin.append v p))‖ ≤ M := by
    by_contra none
    push Not at none
    choose v hv p hp sign bad using fun q : ℕ => none ((q : ℝ) + 1) (q : ℝ) (by positivity) (Nat.cast_nonneg q)
    obtain ⟨M, _, reads⟩ := along v p sign hv hp
    obtain ⟨q, ⟨r, read⟩, large⟩ := ((reads 0 1 one_pos).and_eventually (eventually_ge_atTop ⌈M⌉₊)).exists
    obtain ⟨word, mem, ordinary, over⟩ := bad q r
    have h₁ := read.ordinary word mem ordinary
    have h₂ : M ≤ q := (Nat.le_ceil M).trans (by exact_mod_cast large)
    linarith
  obtain ⟨M, T₁, positive, low, bound⟩ := bounded
  refine ⟨M, positive, fun weight ε hε => ?_⟩
  by_contra none
  push Not at none
  choose v hv p hp sign bad using fun q : ℕ => none (max T₁ q) (le_max_of_le_left low)
  obtain ⟨M', _, reads⟩ := along v p sign hv fun q => farFree_mono F (Nat.cast_nonneg q) (le_max_right _ _) (hp q)
  obtain ⟨q, r, read⟩ := (reads weight ε hε).exists
  have own : p q ∈ farFree F T₁ := farFree_mono F low (le_max_left _ _) (hp q)
  obtain ⟨r', small⟩ := bound (v q) (hv q) (p q) own (sign q)
  refine bad q r ⟨fun word mem ordinary => ?_, read.close, read.free⟩
  rw [representative_jet_eq r r' word]
  exact small word mem ordinary


/-- The selected first-band reads and their earlier ray families give
the far atlas estimates used to construct the wide square.
Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
theorem atlasFarReads_of_preparedFirstBand {power : ℝ} (anchors : PacketRegimeWitness C₀)
    {T₀ : ℝ} (nonneg : 0 ≤ T₀) (wide : farFree F T₀ ⊆ D.freeDomain)
    (background : K.background = D.background) (logarithm : K.logarithm = D.logarithm)
    (prepares : ∀ R : PacketRequest m n k b, OrdinaryRequirementsAtGerm R →
      ∃ (W : PacketRequest m n k b) (reserve : ℝ) (reserve0 : 0 ≤ reserve)
        (near : Set (ComplexSpace n)) (jets : ℕ) (gap : ℝ),
        IsOpen near ∧ Blueprint.complexify b ∈ near ∧ 0 ≤ gap ∧
        PreparedFirstBandReadsAt K D mark power R W reserve reserve0 ∧
        RealRaysIn D mark power (W.familyAdmission reserve reserve0) near jets gap) :
    AtlasFarReads D K.toPacketAtlas := by
  intro R germ
  obtain ⟨W, reserve, reserve0, near, jets, gap, opened, centre, gap0, reads, families⟩ := prepares R germ
  have quarter : 0 < W.backstep / 4 := by linarith [W.backstep_positive]
  obtain ⟨box, N, compact, fit, openN, centreN, strips⟩ :=
    exists_pointStrips_slow b (opened.inter W.ordinary.larger_open)
      ⟨centre, W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ)⟩
  have along :=
    farSequenceReads_on_preparedFirstBand anchors nonneg wide background logarithm R W reserve0
      reads gap0 families compact fit (strips _ quarter)
  obtain ⟨M, positive, bounded⟩ := farReads_of_along along
  exact ⟨N, M, openN, centreN, positive, bounded⟩

/-- A scalar with the frame of a served chart is read over whole far regions.
Source: `04-calculus.tex:46–77,197–241,494–605,675–687`. -/
theorem AngularChartLaw.farReads {power : ℝ} (law : AngularChartLaw K D power mark)
    {order : ℕ} (large : 2 < power) (serve : ServesFrame D mark order power)
    (slow : SlowBackgrounds D) (anchors : PacketRegimeWitness C₀) {T₀ : ℝ} (nonneg : 0 ≤ T₀) (wide : farFree F T₀ ⊆ D.freeDomain)
    (background : K.background = D.background) (logarithm : K.logarithm = D.logarithm) :
    AtlasFarReads D K.toPacketAtlas := by
  intro R germ
  obtain ⟨N, opened, inside, along⟩ := law.farSequenceReads large serve slow anchors nonneg wide background logarithm R
    germ
  obtain ⟨M, positive, bounded⟩ := farReads_of_along along
  refine ⟨N, M, opened, inside, positive, fun weight ε ε0 => ?_⟩
  obtain ⟨T, T0, reads⟩ := bounded weight ε ε0
  refine ⟨T, T0, fun v hv p hp sign => ?_⟩
  obtain ⟨r, read⟩ := reads v hv p hp sign
  exact ⟨r, ⟨read.ordinary, read.close, read.free⟩⟩

#print axioms farSequenceReads_on_preparedFirstBand
#print axioms farSequenceReads_at
#print axioms farReads_of_along
#print axioms AngularChartLaw.farSequenceReads
#print axioms atlasFarReads_of_preparedFirstBand
#print axioms AngularChartLaw.farReads

end Hilbert16.CleanRoom
