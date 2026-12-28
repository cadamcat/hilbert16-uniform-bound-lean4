import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.SolvedAnswerCofinalColumns
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCofinalColumns
import Hilbert16.CleanRoom.Calculus.SolvedColumnDetuning
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedMemberPaysFor
import Hilbert16.CleanRoom.Calculus.SolvedReplies
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.RequestRooms.AngularRooms
/-! # The estimates on the fitted ordinary room of a solved answer

The finite old demand is fixed before the old answer. The ordinary
neighbourhood and numerical controls of its solved reply then use the
actual selected member trials and the actual old sweeps.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:34–77,101–127,223–241,943–1105`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

variable {G : LiftedImplicitGraph S R B}
variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {C' : PacketCore G.Lift F n b} (atoms : (Fin v → ItemDomainLists m n b) → Fin v → FrameAtom C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q) (g' : Fin v → PacketRequest m n k b → ℝ)
  (window : PacketRequest m n k b → ℝ)

local notation "safeAt" => fun a c {_} A => oldSafeTimes A₀ branch (solvedColumnDetuning A₀ a) a c A

/-- All selected members reply in a common room of one prepared old
answer. The room and numerical receipts are fixed before the family.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:34–77,223–241,943–1105`. -/
structure SolvedEstimatesReserved (kept : KeptItems m v) (marked : Prop) : Prop where
  shape : ∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q'
  pay : ∀ (items : Fin v → PacketRequest m n k b) (part : Set (Fin v)),
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
      (∀ x, kept.Holds items part x (need x)) ∧
      ∀ (B : ℕ) (a : A₀.Answer), A₀.On a univ → Contains (A₀.working a) need univ level powers →
        (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
        ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (side reserve : ℝ) (settled : PacketRequest m n k b → Prop)
            (sweeps : CurveSweeps V'.chart (A₀.good a).index),
          0 ≤ reserve ∧ near ⊆ sweeps.near ∧ sweeps.order ≤ jets ∧
          (∀ c y, sweeps.value c y = (A₀.good a).sweeps.value c (realOrdinaryGraphInput y (branch y))) ∧
          sweeps.owner = (A₀.good a).sweeps.owner ∧ sweeps.offset = (A₀.good a).sweeps.offset ∧
          sweeps.period = (A₀.good a).sweeps.period ∧ IsOpen near ∧ Blueprint.complexify b ∈ near ∧
          ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a).controls side jets c → settled c →
          ∀ (lists : Fin v → ItemDomainLists m n b) {w : ℕ} (index : Fin (w + 1) → Fin v), range index ⊆ part →
          ∀ (closed : ∀ e, ClosedItems (atoms lists (index e)).core (items (index e)))
            (_ : ∀ e, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ (atoms lists (index e)).core.ordinaryDomain)
            (_ : ∀ e, OrdinaryRoomFits (atoms lists (index e)).core (PacketRequest.empty c.ordinary)
              { c.withItems (items (index e)) with ordinaryDomainRequirements := [] })
            (_ : ∀ e, BackgroundRoomFits (atoms lists (index e)).core (PacketRequest.empty c.ordinary)
              (c.withItems (items (index e))))
            (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → SheetPreparedAdmission A reserve →
            ∀ seed : ∀ e i, PacketFlagEvaluation (atoms lists (index e)).core ((A.withItems (items (index e))).test i),
              (∀ e e' i, (seed e i).lift = (seed e' i).lift) →
              (marked → ∀ e i, (seed e i).lift = V'.mark (A.test i).path.freeLog) → ∀ δ : ℝ, 0 < δ →
              ListReplyWithin (⟨c, fun e => items (index e)⟩ : ListRequest m n k (w + 1) b) A (fun e => atoms lists (index e))
                (fun e => (closed e).cuts c) seed (fun e => g' (index e)) (solvedGood A₀ branch a δ) (window c)

/-- At each old answer the rooms of the finite member calculations
and the selected sweep room fit one ordinary neighbourhood. -/
theorem solvedEstimatesReserved_of_members (K : Fin v → MemberKept m v)
    (padding : Fin v → PacketRequest m n k b → ℕ → ℕ → A₀.Answer → ℝ)
    (padding0 : ∀ e Wi d B a, 0 ≤ padding e Wi d B a) (marked : Prop)
    (shape : ∀ e Q Q', Q.SameGrowthShape Q' → g' e Q = g' e Q')
    (rooms : Fin v → PacketRequest m n k b → ℕ → ℕ → A₀.Answer → Set (ComplexSpace n))
    (orders : Fin v → PacketRequest m n k b → ℕ → ℕ → A₀.Answer → ℕ)
    (settled : Fin v → PacketRequest m n k b → ℕ → ℕ → A₀.Answer → PacketRequest m n k b → Prop)
    (roomFits : ∀ e Wi d B a, IsOpen (rooms e Wi d B a) ∧ Blueprint.complexify b ∈ rooms e Wi d B a)
    (pays : ∀ e, MemberPaysOnWithControlsFor (G := G) A₀ V' branch g' safeAt atoms e (K e) window
      (rooms e) (orders e) (settled e) (fun Wi d B a {_ _} A => SheetPreparedAdmission A (padding e Wi d B a)) marked)
    (columns : SolvedColumns A₀ V' branch) :
    SolvedEstimatesReserved A₀ atoms V' branch g' window (KeptItems.ofMembers K) marked := by
  classical
  refine ⟨shape, fun items part => ?_⟩
  choose need level powers depth holds rest using fun e => pays e items
  let members : List (Fin v) := (List.finRange v).filter fun e => decide (e ∈ part)
  have inPart : ∀ e ∈ members, e ∈ part := fun e h => of_decide_eq_true (List.mem_filter.mp h).2
  have mem_members {e : Fin v} (he : e ∈ part) : e ∈ members := List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true he⟩
  let room₀ : OrdinaryRoom (n + q) (Fin.append b u) := concentricRoom (Fin.append b u) one_pos
  let needJ : Fin v → PacketRequest m (n + q) k (Fin.append b u) := fun x =>
    members.foldr (fun e acc => joinDemands (need e x) acc) (PacketRequest.empty room₀)
  let levelJ : ℕ := members.foldr (fun e acc => max (level e) acc) 0
  let powersJ : List ℕ := members.flatMap powers
  refine ⟨needJ, levelJ, powersJ, fun x => holds_foldr_join K items part x (fun e => need e x) (fun e => holds e x) room₀ members inPart,
    fun B a on contains orderJ orderT => ?_⟩
  have containsE (e : Fin v) (he : e ∈ part) : Contains (A₀.working a) (need e) univ (level e) (powers e) := by
    have le : level e ≤ levelJ := le_foldr_max level members e (mem_members he)
    exact ⟨fun x _ => (demandsIn_foldr_join (fun e => need e x) _ members e (mem_members he)).trans (contains.demands x (mem_univ x)),
      (Nat.cast_le.mpr le).trans contains.side, le.trans contains.jet, le.trans contains.taylor,
      fun p hp => contains.buffers p (List.mem_flatMap.mpr ⟨e, mem_members he, hp⟩)⟩
  choose side reply using fun e : {e // e ∈ part} =>
    rest e.1 B a on (containsE e.1 e.2) orderJ orderT
  obtain ⟨sweeps, value, owner, offset, period⟩ := columns a
  let columnRoom := sweeps.near
  let columnJets := sweeps.order
  let roomFor (e : {e // e ∈ part}) := rooms e.1 (items e.1) (depth e.1) B a
  let orderFor (e : {e // e ∈ part}) := max (orders e.1 (items e.1) (depth e.1) B a) (m + 6)
  let near := columnRoom ∩ ⋂ e : {e // e ∈ part}, roomFor e
  let jets := max (m + 3) (max columnJets (∑ e, orderFor e))
  let side' : ℝ := ∑ e, |side e|
  let time (e : {e // e ∈ part}) := padding e.1 (items e.1) (depth e.1) B a
  let reserve : ℝ := ∑ e, time e
  have time0 (e : {e // e ∈ part}) : 0 ≤ time e := padding0 _ _ _ _ _
  have reserve0 : 0 ≤ reserve := Finset.sum_nonneg fun e _ => time0 e
  have timeLe (e : {e // e ∈ part}) : time e ≤ reserve :=
    Finset.single_le_sum (f := time) (fun x _ => time0 x) (Finset.mem_univ e)
  have jetsLe (e : {e // e ∈ part}) : orderFor e ≤ jets :=
    (Finset.single_le_sum (f := orderFor) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have sideLe (e : {e // e ∈ part}) : side e ≤ side' := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun e => |side e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  have columnJet : columnJets ≤ jets := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨near, jets, side', reserve, (fun c => ∀ e ∈ part, settled e (items e) (depth e) B a c), sweeps,
    reserve0, inter_subset_left, columnJet, value, owner, offset, period,
    sweeps.near_open.inter (isOpen_iInter_of_finite fun e => (roomFits e.1 _ _ _ _).1),
    ⟨sweeps.near_mem, mem_iInter.mpr fun e => (roomFits e.1 _ _ _ _).2⟩, ?_⟩
  intro c follows paid lists w index sub closed ordinary fits background ι A angular carries admitted seed lifts seedMarks δ hδ
  obtain ⟨H, common, cofinal⟩ :=
    SolvedColumns.cofinal_of_sweeps A₀ a sweeps value offset period A carries (follows.close.trans inter_subset_left)
      (columnJet.trans follows.jets_le) (columnJet.trans follows.taylor_le) follows.safe
  have order : m + 3 ≤ c.taylorOrder := (le_max_left _ _).trans follows.taylor_le
  refine listReplyWithin_of_memberReplies (W := (⟨c, fun p => items (index p)⟩ : ListRequest m n k (w + 1) b)) A
    (fun p => atoms lists (index p)) (fun p => (closed p).cuts c) seed (fun p => g' (index p))
    (solvedGood A₀ branch a δ) angular order (cols := oldSafeTimes A₀ branch (solvedColumnDetuning A₀ a) a c A) common cofinal (fun p => ?_)
  let e : {e // e ∈ part} := ⟨index p, sub (mem_range_self p)⟩
  have fitted : FollowsControls G (roomFor e) (A₀.working a).controls (side e) (orderFor e) c :=
    { follows with
      side_le := (sideLe e).trans follows.side_le
      jets_le := (jetsLe e).trans follows.jets_le
      taylor_le := (jetsLe e).trans follows.taylor_le
      close := fun _ h => mem_iInter.mp (follows.close h).2 e }
  exact reply e c fitted (paid e.1 e.2) lists index p rfl closed ordinary fits background ι A angular
    carries (admitted.smaller (time0 e) (timeLe e)) seed lifts seedMarks δ hδ

#print axioms solvedEstimatesReserved_of_members

end Hilbert16.CleanRoom.Series
