import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.OldTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.ChartRooms
/-!
# Controls for the angular rooms

Reading a family of a refinement at the earlier request restricts the rooms to the earlier
request's forward range. The common angles stay below the earlier ceilings. A family whose members use different join angles
is not in the angular rooms of any request, and no member of an angular family has a join angle
above the request's ceiling. The admission of trial rooms is asked of the families that the old
chart's construction accepts, so it demands neither a test outside every controlled family nor a
test without the ordinary Taylor control at the request's Taylor order.
Source: `03-separation.tex:36–43,91–99,115–147,191–204,1358`; `04-calculus.tex:34–52,223–231,291–304`;
`02-flags.tex:581–617`.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- Restricting a test of a refinement to the forward range of the earlier request
preserves the angular parameters.
Source: `03-separation.tex:91–99,142–147`; `04-calculus.tex:223–231,291–304`. -/
theorem PacketTest.InAngularRoomsAt.weaken {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    {p : AngularParameters m} (h : T.InAngularRoomsAt p) (hR : R.Refines Q) :
    (T.weaken hR).InAngularRoomsAt p := by
  obtain ⟨joins, side, upper, buffer, lower⟩ := h
  have starts (sign : Bool) (j : Fin m) :
      (T.geometry.room sign j).start ≤ T.workingAnchor - R.backstep :=
    (T.geometry.common_start sign j).trans_le (T.commonStart_le_weakenCut hR)
  exact ⟨joins, side, fun s j u hu => upper s j u ((starts s j).trans_lt hu), buffer,
    fun s j hj u hu => lower s j hj u ((starts s j).trans_lt hu)⟩

/-- The memberwise restriction of an angular family of a refinement to the earlier
request is an angular family of that request.
Source: `03-separation.tex:91–99,142–147,191–204`; `04-calculus.tex:223–231,291–304`. -/
theorem ControlledPacketTests.InAngularRooms.of_refines {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {B : ControlledPacketTests F b R ι} (hR : R.Refines Q)
    (tests : ∀ i, B.test i = (A.test i).weaken hR) (hA : A.InAngularRooms) :
    B.InAngularRooms := by
  obtain ⟨p, large, inside⟩ := hA
  refine ⟨p, hR.2.2.2.2.1.trans large, fun i => ?_⟩
  rw [tests i]
  exact (inside i).weaken hR

/-- The request with every join ceiling halved and everything else kept. -/
def PacketRequest.halveJoinCeilings (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    maximumJoinEpsilon := fun j => R.maximumJoinEpsilon j / 2
    maximumJoinEpsilon_positive := fun j => half_pos (R.maximumJoinEpsilon_positive j) }

/-- Halving the join ceilings is a refinement.
Source: `03-separation.tex:91–99,142–147`. -/
theorem PacketRequest.refines_halveJoinCeilings (R : PacketRequest m n k b) :
    R.Refines R.halveJoinCeilings :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl,
    fun j => half_le_self (R.maximumJoinEpsilon_positive j).le, fun _ h => h, subset_rfl,
    le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

/-- Control: a family in the angular rooms of the request with halved join ceilings, read at the
original request, is ADMITTED there. (With join angles required equal to the request's ceilings
no nonempty such family was admitted at both requests.)
Source: `04-calculus.tex:291–304`; `03-separation.tex:142–147`. -/
theorem ControlledPacketTests.InAngularRooms.halveJoinCeilings_admitted {ι : Type}
    {A : ControlledPacketTests F b R.halveJoinCeilings ι} {B : ControlledPacketTests F b R ι}
    (tests : ∀ i, B.test i = (A.test i).weaken R.refines_halveJoinCeilings)
    (hA : A.InAngularRooms) : B.InAngularRooms :=
  ControlledPacketTests.InAngularRooms.of_refines R.refines_halveJoinCeilings tests hA

/-- Control: a family two of whose members use different join angles at some level is REJECTED
by the angular rooms of every request.
Source: `03-separation.tex:191–204,1358`; `04-calculus.tex:46–52`. -/
theorem ControlledPacketTests.InAngularRooms.not_of_epsilon_ne {ι : Type}
    {A : ControlledPacketTests F b R ι} (i i' : ι) (j : Fin m)
    (different : (A.test i).geometry.epsilon j ≠ (A.test i').geometry.epsilon j) :
    ¬ A.InAngularRooms := by
  rintro ⟨p, -, inside⟩
  exact different (((inside i).1 j).trans ((inside i').1 j).symm)

/-- Control: common join angles above the request's ceiling at some level are REJECTED for every
nonempty family.
Source: `03-separation.tex:36–43,191–199`; `02-flags.tex:581–587`. -/
theorem ControlledPacketTests.not_inAngularRoomsAt_of_ceiling_lt {ι : Type}
    {A : ControlledPacketTests F b R ι} (i : ι) (p : AngularParameters m) (j : Fin m)
    (above : R.maximumJoinEpsilon j < p.epsilon j) :
    ¬ ∀ i, (A.test i).InAngularRoomsAt p :=
  fun inside => absurd ((inside i).epsilon_le j) (not_le.mpr above)

/-- Control: a nonempty angular family has one join angle vector, common to all its members and
at most the request's ceilings.
Source: `03-separation.tex:36–43,191–199,1358`. -/
theorem ControlledPacketTests.InAngularRooms.common_epsilon_le {ι : Type}
    {A : ControlledPacketTests F b R ι} (h : A.InAngularRooms) (i : ι) :
    ∃ epsilon : Fin m → ℝ, (∀ i' j, (A.test i').geometry.epsilon j = epsilon j) ∧
      ∀ j, epsilon j ≤ R.maximumJoinEpsilon j := by
  obtain ⟨p, -, inside⟩ := h
  exact ⟨p.epsilon, fun i' j => (inside i').1 j, (inside i).epsilon_le⟩

/-- Control: the former admission, with every join angle equal to the request's ceiling, is the
case `p.epsilon = R.maximumJoinEpsilon`.
Source: `03-separation.tex:36–43`; `04-calculus.tex:46–52`. -/
theorem ControlledPacketTests.InAngularRooms.of_ceiling {ι : Type}
    {A : ControlledPacketTests F b R ι} (side : ℝ) (large : R.minimumSideWeight ≤ side)
    (rooms : ∀ i, (A.test i).InAngularRoomsAt ⟨side, R.maximumJoinEpsilon⟩) :
    A.InAngularRooms :=
  ⟨⟨side, R.maximumJoinEpsilon⟩, large, rooms⟩

/-- The admission of trial rooms on the angular rooms of a request, asked of every controlled
family in the angular rooms: every member is in the rooms. `OldChartTrialConstruction.angular`
asks less, `AngularTrialAdmission` (see `AngularFamilyAdmission.trial`).
Source: `04-calculus.tex:34–52,663–673,795–819`. -/
def AngularFamilyAdmission (R : PacketRequest m n k b) (rooms : PacketTest F n b R → Prop) :
    Prop :=
  ∀ (ι : Type) (A : ControlledPacketTests F b R ι), A.InAngularRooms → ∀ j, rooms (A.test j)

/-- The same test with a smaller declared ordinary half-width. -/
def PacketTest.withOrdinaryHalfWidth (T : PacketTest F n b R) (w : ℝ) (positive : 0 < w)
    (small : w ≤ T.ordinary.halfWidth) : PacketTest F n b R :=
  { T with
    ordinary :=
      { T.ordinary with
        halfWidth := w
        halfWidth_positive := positive
        forward_domain := fun z start width =>
          T.ordinary.forward_domain z start (width.trans_le small) } }

/-- A buffered test with its own angles strictly below a ceiling yields a buffered test, with the
same angles, that is a member of no controlled family of its request: its declared ordinary
half-width is below the height of a good-contour point of one of its rooms
(`ControlledPacketTests.ordinary_room_width`).
Source: `04-calculus.tex:46–77,745–786`. -/
theorem PacketTest.exists_outside_controlled_families (T : PacketTest F n b R) (j : Fin m)
    (angular : T.InAngularRoomsAt ⟨T.geometry.sideWeight, T.geometry.epsilon⟩)
    (strict : T.geometry.epsilon j < R.maximumJoinEpsilon j) :
    ∃ U : PacketTest F n b R,
      U.InAngularRoomsAt ⟨U.geometry.sideWeight, U.geometry.epsilon⟩ ∧
      U.geometry.epsilon j < R.maximumJoinEpsilon j ∧
      ∀ (ι : Type) (A : ControlledPacketTests F b R ι) (i : ι), A.test i ≠ U := by
  let B := T.geometry.room true j
  let u := B.start + 1
  have after : B.start < u := by dsimp [u]; linarith
  let z : ℂ := ⟨u, B.good u⟩
  have good : 0 < B.good u := (B.collar_small u after).1
  have zRoom : z ∈ B.domain := by
    have collar := B.collar_positive u after
    have side := B.side_positive u after
    obtain ⟨lower, middle, upper⟩ := B.ordered u after
    change B.start < u ∧ B.lower u < signedHeight true z ∧ signedHeight true z < B.upper u
    have height : signedHeight true z = B.good u := by simp [signedHeight, lateralSign, z]
    rw [height]
    exact ⟨after, by linarith, by linarith⟩
  let w := min (T.ordinary.halfWidth / 2) (B.good u / 2)
  have wPositive : 0 < w := lt_min (half_pos T.ordinary.halfWidth_positive) (half_pos good)
  refine ⟨T.withOrdinaryHalfWidth w wPositive
    ((min_le_left _ _).trans (half_le_self T.ordinary.halfWidth_positive.le)), angular, strict, ?_⟩
  intro ι A i eq
  have width := A.ordinary_room_width i true j z
  rw [eq] at width
  have bad : |z.im| < w := width zRoom
  have im : |z.im| = B.good u := abs_of_pos good
  rw [im] at bad
  have le : w ≤ B.good u / 2 := min_le_right _ _
  linarith

/-- Control: a buffered test outside every controlled family is REJECTED as a demand of the
admission. Rooms that leave it out still satisfy the family admission, while an admission of
every buffered test at its own parameters would have to contain it.
Source: `04-calculus.tex:34–52,663–673,795–819,839–854`. -/
theorem AngularFamilyAdmission.not_demanded (U : PacketTest F n b R)
    (angular : U.InAngularRoomsAt ⟨U.geometry.sideWeight, U.geometry.epsilon⟩)
    (outside : ∀ (ι : Type) (A : ControlledPacketTests F b R ι) (i : ι), A.test i ≠ U) :
    AngularFamilyAdmission R (fun T => T ≠ U) ∧
      ¬ ∀ T : PacketTest F n b R,
        T.InAngularRoomsAt ⟨T.geometry.sideWeight, T.geometry.epsilon⟩ → T ≠ U :=
  ⟨fun ι A _ j => outside ι A j, fun every => every U angular rfl⟩

/-- Control: every member of a controlled family in the angular rooms is ADMITTED: the family
admission puts it in the rooms.
Source: `04-calculus.tex:34–52,663–673`. -/
theorem AngularFamilyAdmission.member {rooms : PacketTest F n b R → Prop}
    (h : AngularFamilyAdmission R rooms) {ι : Type} {A : ControlledPacketTests F b R ι}
    (hA : A.InAngularRooms) (j : ι) : rooms (A.test j) :=
  h ι A hA j

/-- The admission of trial rooms as `OldChartTrialConstruction.angular` asks it at one prepared
request `W` with comparisons `comparisons`: every member of a family that `construct` accepts is in
the rooms. Such a family is in the angular rooms, its threshold covers the comparisons, its
ordinary coordinates have common complex Taylor-error constants at the Taylor order of `W`, and
its reference backgrounds are the old chart's real backgrounds.
Source: `04-calculus.tex:34–57,66–68,663–673,780–786,795–819,839–854`. -/
def AngularTrialAdmission {Tag : Type} {q : ℕ} {root : Space q}
    (P : OrdinaryImplicitProblem Tag F n q b root) (R₀ : RealRegularImplicitProblem (n + k) q)
    (B : RealOrdinaryBranch R₀) (W : PacketRequest m n k b)
    (comparisons : List (RateExpression m)) (rooms : PacketTest F n b W → Prop) : Prop :=
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι), A.InAngularRooms → A.Covers comparisons →
    OrdinaryTaylorControl A W.taylorOrder → OldChartReferenceFamily P R₀ B A →
      ∀ j, rooms (A.test j)

/-- Control: the field `OldChartTrialConstruction.angular` is `AngularTrialAdmission` at every
prepared request.
Source: `04-calculus.tex:34–57,663–673,795–819,839–854`. -/
theorem OldChartTrialConstruction.angular_admission {Tag : Type} {q : ℕ} {root : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b root} {R₀ : RealRegularImplicitProblem (n + k) q}
    {B : RealOrdinaryBranch R₀} (C : OldChartTrialConstruction P R₀ B)
    (R : PacketRequest m n k b) (O : PacketRequest m (n + q) k (Fin.append b root))
    (Q : OrdinaryInterpolationRequest q R₀.root) :
    AngularTrialAdmission P R₀ B (C.access.prepare R O Q).working
      (C.access.prepare R O Q).comparisons (C.rooms R O Q) :=
  C.angular R O Q

/-- The admission on every angular family gives the admission on the families `construct`
accepts.
Source: `04-calculus.tex:34–57,663–673`. -/
theorem AngularFamilyAdmission.trial {Tag : Type} {q : ℕ} {root : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b root} {R₀ : RealRegularImplicitProblem (n + k) q}
    {B : RealOrdinaryBranch R₀} {W : PacketRequest m n k b}
    {comparisons : List (RateExpression m)} {rooms : PacketTest F n b W → Prop}
    (h : AngularFamilyAdmission W rooms) : AngularTrialAdmission P R₀ B W comparisons rooms :=
  fun ι A hA _ _ _ => h ι A hA

/-- Control: every member of a family that `construct` accepts is ADMITTED.
Source: `04-calculus.tex:34–57,663–673`. -/
theorem AngularTrialAdmission.member {Tag : Type} {q : ℕ} {root : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b root} {R₀ : RealRegularImplicitProblem (n + k) q}
    {B : RealOrdinaryBranch R₀} {W : PacketRequest m n k b}
    {comparisons : List (RateExpression m)} {rooms : PacketTest F n b W → Prop}
    (h : AngularTrialAdmission P R₀ B W comparisons rooms) {ι : Type}
    {A : ControlledPacketTests F b W ι} (hA : A.InAngularRooms) (covers : A.Covers comparisons)
    (taylor : OrdinaryTaylorControl A W.taylorOrder) (reference : OldChartReferenceFamily P R₀ B A)
    (j : ι) : rooms (A.test j) :=
  h ι A hA covers taylor reference j

/-- A test that no controlled family with the ordinary Taylor control at order `N` contains. -/
def PacketTest.TaylorExcluded {W : PacketRequest m n k b} (U : PacketTest F n b W) (N : ℕ) :
    Prop :=
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (i : ι), A.test i = U →
    OrdinaryTaylorControl A N → False

/-- Control: a member of an angular family that is excluded from every family with the ordinary
Taylor control at the request's Taylor order is NOT demanded. Rooms that leave it out satisfy the
admission, while the admission on every angular family fails for those rooms.
Source: `04-calculus.tex:46–57,663–673,780–786,839–854`. -/
theorem AngularTrialAdmission.not_demanded_of_taylorExcluded {Tag : Type} {q : ℕ}
    {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
    {R₀ : RealRegularImplicitProblem (n + k) q} {B : RealOrdinaryBranch R₀}
    {W : PacketRequest m n k b} {comparisons : List (RateExpression m)}
    (U : PacketTest F n b W) (excluded : U.TaylorExcluded W.taylorOrder)
    {ι : Type} (A : ControlledPacketTests F b W ι) (hA : A.InAngularRooms) (i : ι)
    (member : A.test i = U) :
    AngularTrialAdmission P R₀ B W comparisons (fun T => T ≠ U) ∧
      ¬ AngularFamilyAdmission W (fun T => T ≠ U) :=
  ⟨fun κ A' _ _ taylor _ j eq => excluded κ A' j eq taylor, fun h => h ι A hA i member⟩

/-- A test whose own order-`N` complex Taylor comparison at one ordinary coordinate has no
constant on its rooms past the backstep is excluded from every family with the ordinary Taylor
control at order `N`.
Source: `04-calculus.tex:46–57,780–783`. -/
theorem PacketTest.taylorExcluded_of_comparison {W : PacketRequest m n k b}
    (U : PacketTest F n b W) (N : ℕ) (j : Fin n)
    (unbounded : ∀ C : ℝ, ∃ (sign : Bool) (band : Fin m) (u v : ℝ),
      (u : ℂ) + Complex.I * v ∈ (U.geometry.room sign band).domain ∧
      U.workingAnchor - W.backstep ≤ u ∧
      C * |v| ^ (N + 1) <
        ‖U.ordinary.value ((u : ℂ) + Complex.I * v) j -
          realTaylor N (fun w => (U.ordinary.real_reference w j : ℂ)) u v‖) :
    U.TaylorExcluded N := by
  intro ι A i eq T
  obtain ⟨sign, band, u, v, room, forward, large⟩ := unbounded T.constant
  have room' : (u : ℂ) + Complex.I * v ∈ ((A.test i).geometry.room sign band).domain := by
    rw [eq]; exact room
  have forward' : (A.test i).workingAnchor - W.backstep ≤ u := by rw [eq]; exact forward
  have bound : ‖(A.test i).ordinary.value ((u : ℂ) + Complex.I * v) j -
      realTaylor N (fun w => ((A.test i).ordinary.real_reference w j : ℂ)) u v‖ ≤
        T.constant * |v| ^ (N + 1) :=
    T.comparison i sign band j u v room' forward'
  rw [eq] at bound
  linarith

#print axioms ControlledPacketTests.InAngularRooms.iff_ceiling
#print axioms PacketTest.InAngularRoomsAt.epsilon_le
#print axioms PacketTest.InAngularRooms.of_chartTestRooms
#print axioms ControlledPacketTests.InAngularRooms.of_chartTestRooms
#print axioms ControlledPacketTests.InAngularRooms.of_refines
#print axioms ControlledPacketTests.InAngularRooms.halveJoinCeilings_admitted
#print axioms ControlledPacketTests.InAngularRooms.not_of_epsilon_ne
#print axioms ControlledPacketTests.not_inAngularRoomsAt_of_ceiling_lt
#print axioms ControlledPacketTests.InAngularRooms.common_epsilon_le
#print axioms ControlledPacketTests.InAngularRooms.of_ceiling
#print axioms PacketTest.exists_outside_controlled_families
#print axioms AngularFamilyAdmission.not_demanded
#print axioms AngularFamilyAdmission.member
#print axioms OldChartTrialConstruction
#print axioms OldChartTrialConstruction.angular_admission
#print axioms AngularFamilyAdmission.trial
#print axioms AngularTrialAdmission.member
#print axioms AngularTrialAdmission.not_demanded_of_taylorExcluded
#print axioms PacketTest.taylorExcluded_of_comparison

end Hilbert16.Blueprint
