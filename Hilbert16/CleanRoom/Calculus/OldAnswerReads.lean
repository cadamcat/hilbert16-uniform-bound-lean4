import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.SymbolReads
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.RestrictionBoundsBack
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # What an old answer pays on the trials through the sheets

The trials through the sheets of a graph are one family of old tests which the old chart carries in the angular rooms. An old answer
replies on it, with the seeds of its members read from the seed of the frame. The same tests with the common part of their threshold
are such a family as well, so all thresholds of the reply are common comparisons. From the reply every member pays on the trials its
raw functions, those of its backgrounds, its transitions and its zero prefixes, at the marks of the free paths.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–306,795–855`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open Hilbert16.IndependentDerivatives (SymbolBackstepStable)

section Family

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-! ### Seeds at other demands -/

/-- A flag evaluation on a test reads the same test at other finite demands. -/
def flagWithItems {C : PacketCore Tag F n b} {T : PacketTest F n b R} (E : PacketFlagEvaluation C T) (S : PacketRequest m n k b) :
    PacketFlagEvaluation C (T.withItems S) := { E with }

private def castEvaluation {d : ℕ} {f g : LiftedFunction Tag d} {input : ℂ → ComplexSpace d} {D : Set ℂ} (eq : f = g)
    (e : LiftedEvaluation f D input) : LiftedEvaluation g D input :=
  ⟨e.lift, e.jet, by subst eq; exact e.locally_represented⟩

/-- The retained determinations of one scalar on a test, for another scalar with the same backgrounds and logarithms. Its own cutoffs
are read at the mark of the first band. -/
def flagOfFrame {C D : PacketCore Tag F n b} (background : D.background = C.background) (logarithm : D.logarithm = C.logarithm)
    {T : PacketTest F n b R} (e : PacketFlagEvaluation C T) : PacketFlagEvaluation D T where
  lift := e.lift
  root_lifts := by
    have eq : D.firstBand = C.firstBand := Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
    rw [eq]
    exact e.root_lifts
  background sign j i := castEvaluation (congrArg (fun f => f sign j i) background.symm) (e.background sign j i)
  logarithm sign j i := castEvaluation (congrArg (fun f => f sign j i) logarithm.symm) (e.logarithm sign j i)
  background_lift := e.background_lift
  logarithm_lift := e.logarithm_lift
  background_identity := e.background_identity
  logarithm_identity := e.logarithm_identity
  cutoffDomain c := Seed.domain (D.cutoff c) T.input (e.lift true C.firstBand)
  cutoff c := Seed.along (D.cutoff c) T.input (e.lift true C.firstBand)

/-- The seeds of the members of a list from one seed of a scalar with the backgrounds and logarithms of their frame. -/
def listSeeds {C K : PacketCore Tag F n b} {W : ListRequest m n k v b} (L : Fin v → FrameAtom C) (background : K.background = C.background)
    (logarithm : K.logarithm = C.logarithm) {A : ControlledPacketTests F b W.controls ι}
    (seed : ∀ i, PacketFlagEvaluation K (A.test i)) (e : Fin v) (i : ι) :
    PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i) :=
  flagWithItems (flagOfFrame ((L e).background_frame.trans background.symm) ((L e).logarithm_frame.trans logarithm.symm) (seed i))
    (W.items e)

/-! ### Paid functions at other demands and on the plain family -/

variable {A : ControlledPacketTests F b R ι}

theorem RawsPaid.of_items {S : PacketRequest m n k b} {mark : ι → Bool → Fin m → Tag} {V : PacketAtlas Tag F n b}
    {Y : Finset (Bool × PacketLabel m)} {d : ℕ} {H : RateThreshold m} {κ K p : ℝ} (h : RawsPaid (A.withItems S) mark V Y d H κ K p) :
    RawsPaid A mark V Y d H κ K p := h

theorem StepsPaid.of_items {S : PacketRequest m n k b} {mark next : ι → Bool → Fin m → Tag} {log : Bool → Fin m → LiftedFunction Tag (n + k)}
    {V : PacketAtlas Tag F n b} {trim : Bool} {Z : List (TransitionRequest m)} {d : ℕ} {H : RateThreshold m} {K : ℝ}
    (h : StepsPaid (A.withItems S) mark next log V trim Z d H K) : StepsPaid A mark next log V trim Z d H K :=
  fun i t ht z clear high target => h i t ht z ⟨clear.past, clear.upward, clear.usable, clear.above⟩ high target

theorem FlatPaid.of_items {S : PacketRequest m n k b} {mark : ι → Bool → Fin m → Tag} {V : PacketAtlas Tag F n b} {d : ℕ}
    {H : RateThreshold m} {M K p : ℝ} (h : FlatPaid (A.withItems S) mark V d H M K p) : FlatPaid A mark V d H M K p := h

theorem FlatPaid.mono {mark : ι → Bool → Fin m → Tag} {V : PacketAtlas Tag F n b} {d d' : ℕ} {H H' : RateThreshold m} {M M' K K' p p' : ℝ}
    (h : FlatPaid A mark V d H M K p) (le : d' ≤ d) (weaker : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u)
    (hM : M ≤ M') (K0 : 0 ≤ K) (hK : K ≤ K') (hp : p' ≤ p) : FlatPaid A mark V d' H' M' K' p' := fun i sign j z hz clear => by
  have room := BandRoom.belowSide_subset_domain _ hz.1
  refine (h i sign j z ⟨hz.1, hz.2.1, weaker i _ hz.2.2⟩ clear).mono le hM ?_
  exact mul_le_mul hK (defectSize_anti room hp) (defectSize_nonneg _ _ _ _) (K0.trans hK)

variable {L : ℝ} {growth : OrdinaryRoomGrowth A.test ⟨(rateGapPart A.threshold).comparisons ++ (farThreshold m L).comparisons⟩}

/-- Raw functions paid at finitely many sets of labels are paid at every set which they cover, at a stronger threshold and larger
constants. -/
theorem RawsPaid.of_cover {mark : ι → Bool → Fin m → Tag} {V : PacketAtlas Tag F n b} {r : ℕ} {Y : Finset (Bool × PacketLabel m)}
    {Ys : Fin r → Finset (Bool × PacketLabel m)} {d : ℕ} {Hs : Fin r → RateThreshold m} {κs Ks ps : Fin r → ℝ}
    (paid : ∀ p, RawsPaid A mark V (Ys p) d (Hs p) (κs p) (Ks p) (ps p)) (cover : ∀ y ∈ Y, ∃ p, y ∈ Ys p) {H : RateThreshold m}
    {κ K p₀ : ℝ} (weaker : ∀ p i u, H.Ready (A.test i).path u → (Hs p).Ready (A.test i).path u) (hκ : ∀ p, κs p ≤ κ)
    (K0 : ∀ p, 0 ≤ Ks p) (hK : ∀ p, Ks p ≤ K) (hp : ∀ p, p₀ ≤ ps p) : RawsPaid A mark V Y d H κ K p₀ := by
  intro i sign j α hy
  obtain ⟨p, hp'⟩ := cover _ hy
  exact (paid p).mono subset_rfl le_rfl (weaker p) (hκ p) (K0 p) (hK p) (hp p) i sign j α hp'

/-- Transitions paid at finitely many lists are paid at every list which they cover, at a stronger threshold and a larger constant. -/
theorem StepsPaid.of_cover {mark next : ι → Bool → Fin m → Tag} {log : Bool → Fin m → LiftedFunction Tag (n + k)}
    {V : PacketAtlas Tag F n b} {trim : Bool} {r : ℕ} {Z : List (TransitionRequest m)} {Zs : Fin r → List (TransitionRequest m)}
    {d : ℕ} {Hs : Fin r → RateThreshold m} {Ks : Fin r → ℝ} (paid : ∀ p, StepsPaid A mark next log V trim (Zs p) d (Hs p) (Ks p))
    (cover : ∀ t ∈ Z, ∃ p, t ∈ Zs p) {H : RateThreshold m} {K : ℝ}
    (weaker : ∀ p i u, H.Ready (A.test i).path u → (Hs p).Ready (A.test i).path u) (hK : ∀ p, Ks p ≤ K) :
    StepsPaid A mark next log V trim Z d H K := by
  intro i t ht
  obtain ⟨p, hp⟩ := cover t ht
  exact (paid p).mono (fun _ h => h) le_rfl (weaker p) (hK p) i t hp

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_of_fin {r : ℕ} (f : Fin r → ℝ) (pos : ∀ p, 0 < f p) : ∃ c : ℝ, 0 < c ∧ ∀ p, c ≤ f p := by
  induction r with
  | zero => exact ⟨1, one_pos, fun p => p.elim0⟩
  | succ r ih =>
    obtain ⟨c, c0, hc⟩ := ih (fun p => f p.succ) (fun p => pos _)
    refine ⟨min c (f 0), lt_min c0 (pos 0), fun p => ?_⟩
    refine Fin.cases ?_ (fun p => ?_) p
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hc p)

end Family

/-! ### The members of an old reply -/

section Reply

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type} {C : PacketCore Tag F n b}
  {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι} {L : Fin v → FrameAtom C}
  {cuts : ∀ e, WorkingCuts (L e).core (W.member e)} {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
  {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}

/-- At the announced source floor, the selected member pays its raw
and flat defects at the square of that floor, together with the
transitions at the same marks.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,280–306,407–432`. -/
theorem _root_.Hilbert16.CleanRoom.JointGrowth.OwnEstimates.member_paid_at_sourceFloor
    (J : OwnEstimates W A L) (common : CommonFar A A.threshold)
    (e : Fin v) {mark : ι → Bool → Fin m → Tag} (same : ∀ i, (J.evaluation e i).lift = mark i)
    {floor : ℝ} (floorPositive : 0 < floor) (paid : floor ≤ (J.bounds e).sourcePrecision)
    {Q : PacketRequest m n k b} (refines : Q.Refines (W.member e))
    (growth : PacketLabelGrowth (A.withItems (W.items e)) (J.evaluation e) Q (G e Q))
    {d : ℕ} (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K M : ℝ) (next : ι → Bool → Fin m → Tag), CommonFar A H ∧ 0 < K ∧
      (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = mark i sign ⟨j.val + 1, h⟩) ∧
      RawsPaid A mark (L e).core.toPacketAtlas Q.labels d H (G e Q) K (floor * floor) ∧
      (∀ l (Y : Finset (Bool × PacketLabel m)),
        (∀ sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y → bandUse l sign j α ∈ Q.domainUses) →
        RawsPaid A mark (C.backgroundAtlas l) Y d H (G e Q) K (floor * floor)) ∧
      StepsPaid A mark next (fun sign j => C.logarithm sign j j) (L e).core.toPacketAtlas false (W.member e).transitions d H K ∧
      (∀ l (Z : List (TransitionRequest m)), (∀ t ∈ Z, t ∈ (W.member e).transitions) →
        (∀ t ∈ Z, t.prefixValues ≠ 0 → bandUse l t.sign t.band t.prefixValues ∈ (W.member e).domainUses) →
        StepsPaid A mark next (fun sign j => C.logarithm sign j j) (C.backgroundAtlas l) false Z d H K) ∧
      ∀ l, FlatPaid A mark (C.backgroundAtlas l) d H M K (floor * floor) := by
  obtain ⟨H₁, listed, grow⟩ := growth
  let B := J.bounds e
  have wordsR (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ d) : w ∈ (W.member e).derivatives :=
    refines.2.2.1 (words w hw)
  have marks : (fun i => (J.evaluation e i).lift) = mark := funext same
  let H : RateThreshold m := ⟨J.threshold.comparisons ++ H₁.comparisons⟩
  have commonH : CommonFar A H := (commonFar_of_listed common J.threshold_expressions).append (commonFar_of_listed common listed)
  have readyB (i : ι) (u : ℝ) (h : H.Ready (A.test i).path u) : RateThreshold.Ready ⟨B.threshold.comparisons ++ H₁.comparisons⟩ (A.test i).path u := by
    obtain ⟨hJ, hH⟩ := (RateThreshold.ready_append J.threshold H₁).mp h
    exact (RateThreshold.ready_append B.threshold H₁).mpr ⟨J.bounds_ready e i u hJ, hH⟩
  have readyB' (i : ι) (u : ℝ) (h : H.Ready (A.test i).path u) : B.threshold.Ready (A.test i).path u :=
    ((RateThreshold.ready_append B.threshold H₁).mp (readyB i u h)).1
  have count : (0 : ℝ) ≤ B.sourceCount * B.constant := mul_nonneg (Nat.cast_nonneg _) B.constant_positive.le
  let K := max 1 (max (B.sourceCount * B.constant) B.constant)
  have hK₁ : B.sourceCount * B.constant ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : B.constant ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have precision : floor * floor ≤ B.sourcePrecision * B.sourcePrecision :=
    mul_le_mul paid paid floorPositive.le B.sourcePrecision_positive.le
  have logs : (fun sign j => (L e).core.logarithm sign j j) = fun sign j => C.logarithm sign j j := by
    rw [(L e).logarithm_frame]
  obtain ⟨M, flat⟩ := flat_of_bounds B.toUniformPacketBounds wordsR
  refine ⟨H, K, M, fun i => nextLift (J.evaluation e i), commonH,
    zero_lt_one.trans_le (le_max_left _ _), fun i sign j h => ?_, ?_, fun l Y uses => ?_, ?_, fun l Z sub uses => ?_, fun l => ?_⟩
  · show nextLift (J.evaluation e i) sign j = mark i sign ⟨j.val + 1, h⟩
    rw [nextLift, dif_pos h, same i]
  · have raws := raws_of_bounds B.toUniformPacketBounds refines grow words (Y := Q.labels) subset_rfl
    rw [marks] at raws
    exact (raws.mono subset_rfl le_rfl readyB le_rfl count hK₁ precision).of_items
  · have raws := background_raws_of_bounds B.toUniformPacketBounds refines grow words l uses
    rw [marks, (L e).backgroundAtlas_frame] at raws
    exact (raws.mono subset_rfl le_rfl readyB le_rfl count hK₁ precision).of_items
  · have steps := steps_of_bounds wordsR B.toUniformPacketBounds
    rw [marks, logs] at steps
    exact (steps.mono (fun _ h => h) le_rfl readyB' hK₂).of_items
  · have steps := background_steps_of_bounds wordsR B l sub uses
    rw [marks, logs, (L e).backgroundAtlas_frame] at steps
    exact (steps.mono (fun _ h => h) le_rfl readyB' hK₂).of_items
  · have h := flat l
    rw [marks, (L e).backgroundAtlas_frame] at h
    exact (h.mono le_rfl readyB' le_rfl count hK₁ precision).of_items

/-- A member of a reply pays at a smaller request its raw functions, those of its backgrounds at their uses, its transitions and the
zero prefixes of its backgrounds, at the marks of the seeds, with one common threshold and one constant.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,280–306`. -/
theorem ListReply.member_paid (reply : ListReply W A L cuts seed G Good) (common : CommonFar A A.threshold)
    {mark : ι → Bool → Fin m → Tag} (lifts : ∀ e i, (seed e i).lift = mark i) (e : Fin v) {Q : PacketRequest m n k b}
    (refines : Q.Refines (W.member e)) {d : ℕ} (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K p M : ℝ) (next : ι → Bool → Fin m → Tag), CommonFar A H ∧ 0 < K ∧ 0 < p ∧
      (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = mark i sign ⟨j.val + 1, h⟩) ∧
      RawsPaid A mark (L e).core.toPacketAtlas Q.labels d H (G e Q) K p ∧
      (∀ l (Y : Finset (Bool × PacketLabel m)),
        (∀ sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y → bandUse l sign j α ∈ Q.domainUses) →
        RawsPaid A mark (C.backgroundAtlas l) Y d H (G e Q) K p) ∧
      StepsPaid A mark next (fun sign j => C.logarithm sign j j) (L e).core.toPacketAtlas false (W.member e).transitions d H K ∧
      (∀ l (Z : List (TransitionRequest m)), (∀ t ∈ Z, t ∈ (W.member e).transitions) →
        (∀ t ∈ Z, t.prefixValues ≠ 0 → bandUse l t.sign t.band t.prefixValues ∈ (W.member e).domainUses) →
        StepsPaid A mark next (fun sign j => C.logarithm sign j j) (C.backgroundAtlas l) false Z d H K) ∧
      ∀ l, FlatPaid A mark (C.backgroundAtlas l) d H M K p := by
  obtain ⟨J, same, -, -, -, growth, -⟩ := reply
  have positive := (J.bounds e).sourcePrecision_positive
  obtain ⟨H, K, M, next, commonH, K0, bounds⟩ :=
    J.member_paid_at_sourceFloor (G := G) common e (fun i => (same e i).trans (lifts e i)) positive le_rfl
      refines (growth e Q refines) words
  exact ⟨H, K, _, M, next, commonH, K0, mul_pos positive positive, bounds⟩

/-- The evaluations and bounds of a member of a reply, at the marks of the seeds, with the growth of its smaller requests. -/
theorem ListReply.member_bounds (reply : ListReply W A L cuts seed G Good) {mark : ι → Bool → Fin m → Tag}
    (lifts : ∀ e i, (seed e i).lift = mark i) (e : Fin v) :
    ∃ (E : ∀ i, PacketEvaluation (L e).core ((A.withItems (W.items e)).test i))
      (_ : DifferentiatedPacketBounds (A.withItems (W.items e)) E), (∀ i, (E i).lift = mark i) ∧
      ∀ Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) E Q (G e Q) := by
  obtain ⟨J, same, -, -, -, growth, -⟩ := reply
  exact ⟨J.evaluation e, J.bounds e, fun i => (same e i).trans (lifts e i), growth e⟩

end Reply

/-! ### The owning derivative symbols of a restricted core -/

section Symbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type} {C : PacketCore Tag F n b}
  {W : PacketRequest m n k b} {A : ControlledPacketTests F b W ι}

/-- Bounds of a restricted core on a family pay the raw functions and the transitions of every owning derivative symbol of the old core
at every pair of tail requests whose demands the request of the family refines, all at one next determination: that of the evaluations.
Source: `03-separation.tex:91–112,132–205,1380–1392`; `04-calculus.tex:46–77,95–127,280–313,356–402`. -/
theorem symbols_paid_of_restricted (D : ProductRoom C) {K : PacketCore Tag F n b} (core : K = D.core) (common : CommonFar A A.threshold)
    {E : ∀ i, PacketEvaluation K (A.test i)} (B : DifferentiatedPacketBounds A E) {mark : ι → Bool → Fin m → Tag}
    (lifts : ∀ i, (E i).lift = mark i) {G : PacketRequest m n k b → ℝ}
    (growth : ∀ Q, Q.Refines W → PacketLabelGrowth A E Q (G Q)) :
    ∃ next : ι → Bool → Fin m → Tag, (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = mark i sign ⟨j.val + 1, h⟩) ∧
      ∀ {p : Fin m} {slot : ComplexDerivativeSlot (n + k)} (T : OwningDerivativeSymbol C p slot), SymbolBackstepStable T →
      ∀ {R Q : PacketRequest m n k b} (hR : TailRequest p R) (hQ : TailRequest p Q), Q.GrowthExtension R → TailUsesGuarded R →
        (T.demand R hR).Refines W → (T.demand Q hQ).Refines W → T.sideNeed R (G (T.demand R hR)) ≤ R.minimumSideWeight →
        ∀ {d : ℕ}, (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives) →
        ∃ (H : RateThreshold m) (K' p' : ℝ), CommonFar A H ∧ 0 ≤ K' ∧ 0 < p' ∧
          RawsPaid A mark T.atlas Q.labels d H (T.growth Q (G (T.demand Q hQ))) K' p' ∧
          StepsPaid A mark next (fun sign j => C.logarithm sign j j) T.atlas false R.transitions d H K' := by
  subst core
  have marks : (fun i => (D.ofEval (E i)).lift) = mark := funext lifts
  refine ⟨fun i => nextLift (D.ofEval (E i)), fun i sign j h => ?_, fun {_ _} T stable {_ _} hR hQ extension guarded pays pays₀ side {_} words => ?_⟩
  · show nextLift (D.ofEval (E i)) sign j = mark i sign ⟨j.val + 1, h⟩
    rw [nextLift, dif_pos h, ← lifts i]
    rfl
  · obtain ⟨H, K', p', commonH, K0, p0, raws, steps⟩ := symbol_reads T stable hR hQ extension guarded pays common
      (D.ofDifferentiatedBounds B) (D.ofLabelGrowth (growth _ pays)) (D.ofLabelGrowth (growth _ pays₀)) side words
    rw [marks] at raws steps
    exact ⟨H, K', p', commonH, K0, p0, raws, steps⟩

end Symbols

/-! ### The old reply on the trials through the sheets -/

section Served

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

end Served

end Hilbert16.CleanRoom.Series

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open Hilbert16.IndependentDerivatives (SymbolBackstepStable)

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {ν : ℕ} {ι : Type}

/-- The selected old answer read on the literal working trials, with the
frame marks and the location of their samples past the reading cut. -/
structure ReservedWindowListRead (law : PreparedListAnswers V L g) (a : law.Answer)
    (index : Fin (ν + 1) → Fin v) (on : law.On a (range index))
    (A : ControlledPacketTests F b (law.working a).controls ι)
    (point : ι → ℂ) (marks : ι → Bool → Fin m → Tag) where
  seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((law.working a).items (index e))).test i)
  lifts : ∀ e i, (seed e i).lift = marks i
  reply : ListReply ((law.working a).select index) A (fun e => L (index e))
    (fun e => law.cuts a (index e) (law.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
    (fun e => g (index e)) (fun _ => (law.good a).sets 1)
  common : CommonFar A A.threshold
  before : ∀ i, (A.test i).geometry.commonStart < (point i).re

namespace ReservedWindowListRead

variable {law : PreparedListAnswers V L g} {a : law.Answer} {index : Fin (ν + 1) → Fin v}
  {on : law.On a (range index)} {A : ControlledPacketTests F b (law.working a).controls ι}
  {point : ι → ℂ} {marks : ι → Bool → Fin m → Tag} (read : ReservedWindowListRead law a index on A point marks)

include read

end ReservedWindowListRead

end Hilbert16.CleanRoom.Series
