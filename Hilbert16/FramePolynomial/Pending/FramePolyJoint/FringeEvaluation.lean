import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolyScopedGrowth
import Hilbert16.PacketCalculus.SourceChildScopedEval
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Scoped evaluations of polynomial frame children

Source: 03-separation.tex:132–147; 04-calculus.tex:95–109,245–313.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A polynomial frame operand is available as a use of the actual transition
fringe in the shared frame request. -/
abbrev FrameFringeOperandRequested (X : PacketRequest m n k b) (t : TransitionRequest m)
    (hj : t.band.val + 1 < m) (β : Space (t.band.val + 1)) : Prop :=
  (⟨t.sign, ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, β⟩, none, t.band, .fringe⟩ :
    PacketDomainUse m) ∈ X.domainUses

/-- All raw prefixes of a retained child are paid on its incoming fringe.
The refinement carries the literal use into the shared frame request. -/
theorem frameSourceChildFringePrefixes (A : PacketTuple C s) (p : PacketPolynomial s)
    (R X : PacketRequest m n k b)
    (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget)
    (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band α M).terms) :
    ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, hj⟩ : Fin m).castSucc (Fin.snoc α a),
      FrameFringeOperandRequested X t hj β :=
  fun β used => hsrc.2.2.2.1 _ (source_child_fringe_use A p R t ht q α M hq a ha β used)

variable (A : PacketTuple C s) (X O : PacketRequest m n k b) (hXO : X.Refines O)
  {ι : Type} (T : ControlledPacketTests F b O ι)
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))

/-- The actual frame inputs share one intersection of the operand domains
for their requested main uses on this transition's fringe. -/
def frameRawFringeDomain (i : ι) (sign : Bool) (j : Fin m) : Set ℂ := by
  classical
  exact ((T.test i).geometry.room sign j).domain ∩
    ⋂ e : Fin s, ⋂ u ∈ X.domainUses.toFinset,
      if u.sign = sign ∧ u.owner = j ∧ u.region = .fringe ∧ u.backgroundNode = none ∧ u.Owned then
        (source e i).domain u.sign u.label
      else Set.univ

theorem frameRawFringeDomain_mem (i : ι) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).fringe)
    (cover : ∀ e, ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).CoverAt
      (source e i).domain (source e i).backgroundRawDomain z) :
    z ∈ frameRawFringeDomain A X O hXO T source i sign j := by
  classical
  refine ⟨(BandRoom.fringe_subset_belowSide _ hz).1, Set.mem_iInter.mpr fun e =>
    Set.mem_iInter.mpr fun u => Set.mem_iInter.mpr fun listed => ?_⟩
  split
  · rename_i selected
    obtain ⟨side, owner, region, main, owned⟩ := selected
    exact (cover e).1 u.sign u.label
      (mainDemandAt_same_backstep (T.test i) (PacketRequest.frameOverlay_refines_right hXO) rfl
        (Or.inr ⟨u, List.mem_toFinset.mp listed, main, rfl, rfl, owned,
          by unfold PacketTest.ownerRegion; rw [side, owner, region]; exact hz⟩))
  · exact Set.mem_univ _

theorem frameRawFringeDomain_subset (i : ι) (t : TransitionRequest m)
    (hj : t.band.val + 1 < m) (e : Fin s) (β : Space (t.band.val + 1))
    (used : FrameFringeOperandRequested X t hj β) :
    frameRawFringeDomain A X O hXO T source i t.sign t.band ⊆
      (source e i).domain t.sign ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, β⟩ := by
  classical
  intro z hz
  let u : PacketDomainUse m :=
    ⟨t.sign, ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, β⟩, none, t.band, .fringe⟩
  have item := Set.mem_iInter.mp
    (Set.mem_iInter.mp (Set.mem_iInter.mp hz.2 e) u) (List.mem_toFinset.mpr used)
  have owned : u.Owned := Or.inr (Or.inl ⟨rfl, rfl⟩)
  simpa only [ite_eq_left (show u.sign = t.sign ∧ u.owner = t.band ∧ u.region = .fringe ∧
    u.backgroundNode = none ∧ u.Owned from ⟨rfl, rfl, rfl, rfl, owned⟩)] using item

/-- The selected next-band operand is restricted to the common incoming
fringe. Its jets are those of the original operand. -/
def frameRawFringeInputs (i : ι) (t : TransitionRequest m) (hj : t.band.val + 1 < m)
    (e : Fin s) (β : Space (t.band.val + 1)) (used : FrameFringeOperandRequested X t hj β) :
    LiftedEvaluation ((A.core e).raw t.sign ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, β⟩)
      (frameRawFringeDomain A X O hXO T source i t.sign t.band) (T.test i).input :=
  liftedEvaluation_restrict ((source e i).raw t.sign ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, β⟩)
    (frameRawFringeDomain_subset A X O hXO T source i t hj e β used)

variable (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

include bands in
/-- The restricted operands retain the next-band context determination. -/
theorem frameRawFringeInputs_lift (i : ι) (t : TransitionRequest m)
    (hj : t.band.val + 1 < m) (e : Fin s) (β : Space (t.band.val + 1))
    (used : FrameFringeOperandRequested X t hj β) :
    (frameRawFringeInputs A X O hXO T source i t hj e β used).lift =
      (context i).lift t.sign ⟨t.band.val + 1, hj⟩ := by
  let next : Fin m := ⟨t.band.val + 1, hj⟩
  exact ((source e i).raw_lift t.sign next β).trans
    (congrFun (congrFun (bands e i) t.sign) next)

/-- The retained child is evaluated in the original next-band determination
on its common incoming fringe. -/
def frameSubFringeEvaluation (i : ι) (t : TransitionRequest m) (hj : t.band.val + 1 < m)
    (q : PacketPolynomial s) (α : Space (t.band.val + 1))
    (paid : ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      FrameFringeOperandRequested X t hj β) :
    LiftedEvaluation ((polyRawFamily A q).raw t.sign ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, α⟩)
      (frameRawFringeDomain A X O hXO T source i t.sign t.band) (T.test i).input :=
  let next : Fin m := ⟨t.band.val + 1, hj⟩
  (polyRawScopedEval A t.sign next.castSucc (T.test i)
    (frameRawFringeDomain A X O hXO T source i t.sign t.band) ((context i).lift t.sign next)
    (FrameFringeOperandRequested X t hj)
    (frameRawFringeInputs A X O hXO T source i t hj)
    (frameRawFringeInputs_lift A X O hXO T source context bands i t hj) q α paid).1

/-- The selected subexpression uses the original next-band determination. -/
theorem frameSubFringeEvaluation_lift (i : ι) (t : TransitionRequest m) (hj : t.band.val + 1 < m)
    (q : PacketPolynomial s) (α : Space (t.band.val + 1))
    (paid : ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      FrameFringeOperandRequested X t hj β) :
    (frameSubFringeEvaluation A X O hXO T source context bands i t hj q α paid).lift =
      (context i).lift t.sign ⟨t.band.val + 1, hj⟩ :=
  (polyRawScopedEval A t.sign (⟨t.band.val + 1, hj⟩ : Fin m).castSucc (T.test i)
    (frameRawFringeDomain A X O hXO T source i t.sign t.band)
    ((context i).lift t.sign ⟨t.band.val + 1, hj⟩)
    (FrameFringeOperandRequested X t hj)
    (frameRawFringeInputs A X O hXO T source i t hj)
    (frameRawFringeInputs_lift A X O hXO T source context bands i t hj) q α paid).2

/-- Only the actual source operands of the selected subexpression enter
the affine log-growth estimate on its incoming fringe.
Source: 04-calculus.tex:245–268,280–309. -/
theorem frameSubFringeEvaluation_growth (i : ι) (t : TransitionRequest m)
    (hj : t.band.val + 1 < m) (q : PacketPolynomial s) (α : Space (t.band.val + 1))
    (paid : ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      FrameFringeOperandRequested X t hj β)
    (labels : Finset (Bool × PacketLabel m))
    (listed : (t.sign, ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, α⟩) ∈ labels)
    (words : Finset (List (ComplexDerivativeSlot (n + k))))
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ words)
    (Cin ent c : ℝ) (hc : 0 < c) (hent : 0 ≤ ent)
    (z : ℂ) (hz : z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band)
    (hlow : c ≤ (((T.test i).geometry.determination t.sign ⟨t.band.val + 1, hj⟩).scale
      ⟨t.band.val + 1, hj⟩ z).re)
    (hIn : ∀ e, q.UsesInput e →
      ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
        ∀ v, v.Sublist word →
          logPlusNorm (((source e i).raw t.sign ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, β⟩).jet v z) ≤
            Cin * (((T.test i).geometry.determination t.sign ⟨t.band.val + 1, hj⟩).scale
              ⟨t.band.val + 1, hj⟩ z).re + Cin * ent) :
    logPlusNorm ((frameSubFringeEvaluation A X O hXO T source context bands i t hj q α paid).jet word z) ≤
      polyGrowthConst A q labels words Cin c *
        (((T.test i).geometry.determination t.sign ⟨t.band.val + 1, hj⟩).scale
          ⟨t.band.val + 1, hj⟩ z).re + polyGrowthConst A q labels words Cin c * ent := by
  let next : Fin m := ⟨t.band.val + 1, hj⟩
  let D := frameRawFringeDomain A X O hXO T source i t.sign t.band
  let P (β : Space next.val) : Prop := β ∈ polyRawSourcePrefixes A t.sign q next.castSucc α
  let E (e : Fin s) (β : Space next.val) (used : P β) :=
    frameRawFringeInputs A X O hXO T source i t hj e β (paid β used)
  let lifts (e : Fin s) (β : Space next.val) (used : P β) :=
    frameRawFringeInputs_lift A X O hXO T source context bands i t hj e β (paid β used)
  let actual := frameSubFringeEvaluation A X O hXO T source context bands i t hj q α paid
  let sourceEval := polyRawScopedEval A t.sign next.castSucc (T.test i) D
    ((context i).lift t.sign next) P E lifts q α (fun _ used => used)
  have sameLift : actual.lift = sourceEval.1.lift :=
    (frameSubFringeEvaluation_lift A X O hXO T source context bands i t hj q α paid).trans sourceEval.2.symm
  change logPlusNorm (actual.jet word z) ≤ _
  rw [liftedEvaluation_jet_agree_fun rfl actual sourceEval.1 sameLift rfl z hz hz word]
  exact polyRawScopedEval_growth A (T.test i) Cin ent c hc hent t.sign next q α D
    ((context i).lift t.sign next) P E lifts (fun _ used => used) labels listed word words hw
    z hz hlow (fun e he β used v hv => hIn e he β used v hv)

#print axioms frameSubFringeEvaluation_growth
#print axioms frameSourceChildFringePrefixes
#print axioms frameRawFringeDomain_mem
#print axioms frameSubFringeEvaluation

end Hilbert16.FramePolynomial
