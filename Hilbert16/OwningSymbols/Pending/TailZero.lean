import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.OpenTailRequestedFloor
import Hilbert16.OwningSymbols.Pending.TailRequestedFloor
import Hilbert16.OwningSymbols.Pending.TailRequestedItemFits
import Hilbert16.OwningSymbols.Pending.TailRequestedMono
import Hilbert16.OwningSymbols.Pending.TailRequestedShape
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.TailWindow
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The zero tail

Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. The constant tail of `0`: the tree has children `{π_j}` along the prefix before band `p` and `{0}` from band `p`
on along the path `(π, 0, …, 0)`, `∅` elsewhere; raws: the global constant on the
path labels from band `p` on (and at the leaf, with the constant ordinary
coefficient), global zero functions elsewhere (and at the root label when `p > 0`,
with the zero central; when `p = 0` the constant central). Demand: `R` with the two
root labels. Evaluation: constant jets (value at `[]`, zero for nonempty words).
Bounds: past a threshold where every band scale has real part at least one
(`one_le_belowSide_scale`, from the family's comparison expressions), take the
constant `max 1 (logPlusNorm c)`; transitions: on the path the truncation keeps the
child `0` (cutoff above `max 0 budget`), remainder `c - c = 0`; off the path all raws
vanish; sources: none (constants are holomorphic); losses: `lossFactor 0`,
`lossOffset := logPlusNorm c`; join reserve `1/2`; `sideNeed := 0`, growth `max 1 (logPlusNorm c)`.
The free-node sheets (`freeSymbolAtlas_exists`, `symbolTail_free_of_atlas`) are the model. -/

/-- Every independent jet of the zero function vanishes. -/
private theorem complexIndependentJet_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    ∀ x : ComplexSpace d,
      complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) x = 0 := by
  induction word with
  | nil => intro x; rfl
  | cons slot rest ih =>
      intro x
      have hrest : complexIndependentJet rest
          (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := funext ih
      simp [complexIndependentJet, hrest]

private theorem logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  unfold logPlusNorm
  rw [norm_zero, max_eq_left (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one]

/-- The real part of a retained band scale is positive on the room. -/
private theorem scale_re_positive {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j i : Fin m} {z : ℂ} (hji : j ≤ i)
    (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem exceptional_nonnegative (P : FreePath F) (i : Fin m) :
    0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem enteringExceptional_nonnegative (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonnegative P _
  · exact le_rfl

/-- The zero tree: no children, and the zero coefficient array. -/
private def zeroTailAtlas (_C : PacketCore Tag F n b) : PacketAtlas Tag F n b where
  tree := {
    children := fun _ _ _ => ∅
    children_left_finite := fun _ _ _ _ => Set.finite_empty.subset Set.inter_subset_left
    array := 0
    absent_leaf := fun _ _ _ _ => rfl
  }
  raw := fun _ _ => liftedConstant Tag (n + k) 0
  raw_independent := by
    intro _ _ _ _ _ _ _ _ _
    rfl
  central := liftedConstant Tag (n + k) 0
  central_holomorphic := fun _ => analyticOnNhd_const
  root_coverage := fun _ r _ _ => ⟨⟨r, mem_univ _, rfl⟩⟩
  root_identity := fun _ _ _ _ _ => rfl
  coefficient := fun _ _ => {
    domain := univ
    domain_open := isOpen_univ
    contains_germ := mem_univ _
    value := fun _ => 0
    analytic := analyticOnNhd_const
    coefficient_germ := rfl
  }
  terminal_identity := fun _ _ _ _ _ _ => rfl
  absent_raw := fun _ _ _ _ _ _ _ _ => rfl

private theorem zeroTailRaw_value (C : PacketCore Tag F n b) (sign : Bool)
    (α : PacketLabel m) (r : Tag) (x : ComplexSpace (n + k)) :
    ((zeroTailAtlas C).raw sign α).value r x = 0 := rfl

private theorem zeroTail_formula (C : PacketCore Tag F n b) (sign : Bool)
    (α : PacketLabel m) :
    ∃ f : PacketFormula C, LocalPacketFormula C ((zeroTailAtlas C).raw sign α) f := by
  refine ⟨.constant 0, ⟨?_⟩⟩
  intro r x hx
  refine ⟨univ, fun _ _ => 0, isOpen_univ, mem_univ x, subset_univ _, ?_, ?_, ?_⟩
  · intro _ ha
    cases ha
  · intro _ _
    trivial
  · intro _ _
    rfl

/-- Evaluate the zero atlas on the whole plane, with the backward
interval supplied by the containing request.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,101–127. -/
private def zeroTailEval {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {S : PacketRequest m n k b}
    (E : PacketEvaluation C T) (back : S.backstep ≤ R.backstep) : TailEvalOn S (zeroTailAtlas C) E := by
  classical
  refine {
    room := T.tailRoom_of_backstep back
    coverageThreshold := ⟨[]⟩
    coverage_ready := Filter.Eventually.of_forall fun _ _ he => by cases he
    domain := fun _ _ => univ
    domain_open := fun _ _ => isOpen_univ
    raw := fun sign α => ?_
    lift := ?_
    terminal_lift := ?_
    requested := ?_
    domain_uses := ?_ }
  · let ℓ : Tag := if h : α.1.val < m then E.lift sign ⟨α.1.val, h⟩
      else E.terminalLift sign
    refine {
      lift := ℓ
      jet := fun _ _ => 0
      locally_represented := ?_ }
    intro z hz
    refine ⟨univ, ℓ, isOpen_univ, mem_univ _, ?_, ?_⟩
    · rfl
    · intro w hw
      constructor
      · change T.input w ∈ univ
        exact mem_univ _
      · intro word
        change (0 : ℂ) = complexIndependentJet word
          (fun _ : ComplexSpace (n + k) => 0) (T.input w)
        exact (complexIndependentJet_zero word (T.input w)).symm
  · intro sign j α
    change (if h : j.val < m then E.lift sign ⟨j.val, h⟩
      else E.terminalLift sign) = E.lift sign j
    simp
  · intro sign ν
    change (if h : (PacketLabel.leaf m ν).1.val < m then
        E.lift sign ⟨(PacketLabel.leaf m ν).1.val, h⟩
      else E.terminalLift sign) = E.terminalLift sign
    exact dite_eq_right (by
      rw [PacketLabel.leaf, Fin.val_last]
      exact Nat.lt_irrefl _)
  · intro _ _ _ _
    exact subset_univ _
  · intro _ _ _ _
    exact subset_univ _

private theorem zeroTail_jet {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {S : PacketRequest m n k b}
    (E : PacketEvaluation C T) {back : S.backstep ≤ R.backstep} (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((zeroTailEval (S := S) E back).raw sign α).jet word z = 0 := rfl

/-- Zero jets grow at every nonnegative constant, with no extra threshold. -/
private theorem zeroTail_labelGrowth {C : PacketCore Tag F n b}
    {R L S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {E : ∀ i, PacketEvaluation C (A.test i)}
    (Lev : ∀ i, TailEvalOn S (zeroTailAtlas C) (E i))
    (hjet : ∀ i sign α word z, ((Lev i).raw sign α).jet word z = 0)
    {K : ℝ} (hK : 0 ≤ K) :
    TailLabelGrowth L S (zeroTailAtlas C) A Lev K := by
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset (Lev i).room
  refine ⟨(⟨[]⟩ : RateThreshold m), ⟨?_, ⟨?_, ?_⟩⟩⟩
  · intro e he
    cases he
  · intro i sign j α word _hw z hz
    rw [hjet, logPlusNorm_zero]
    exact add_nonneg
      (mul_nonneg hK (scale_re_positive (A.test i).geometry le_rfl
        (orig i sign j .band hz.1.1).1).le)
      (mul_nonneg hK (enteringExceptional_nonnegative (A.test i).path j))
  · intro i sign j α word _hw z hz _demand
    rw [hjet, logPlusNorm_zero]
    exact mul_nonneg hK (scale_re_positive (A.test i).geometry le_rfl
      (orig i sign j .fringe hz.1).1).le

private def zeroTail_transition {C : PacketCore Tag F n b}
    {R S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (L : ∀ i, TailEvalOn S (zeroTailAtlas C) (E i))
    (t : TransitionRequest m) (H : RateThreshold m) :
    TailTransitionOn S (zeroTailAtlas C) A E L t H 1 := by
  let trunc : PrefixTruncation (zeroTailAtlas C).tree t.sign t.band t.prefixValues t.budget :=
    sourcePrefixTruncation (zeroTailAtlas C).tree t.sign t.band t.prefixValues t.budget
  refine {
    truncation := trunc
    truncation_terms := ?_
    remainder := fun _ _ _ => 0
    local_remainder := ?_
    estimate := ?_ }
  · intro a ha
    exact ((trunc.exact_terms a).mp ha).2
  · intro i z hz
    have hzroom : z ∈ ((A.test i).geometry.room t.sign t.band).domain :=
      ((A.test i).ownerRegion_onTail_subset (L i).room t.sign t.band .fringe hz.1).1
    obtain ⟨U, rate, hU, hzU, htag, hrate⟩ :=
      ((E i).logarithm t.sign t.band t.band).locally_represented z hzroom
    let W : Set (ComplexSpace (n + k)) :=
      (C.logarithm t.sign t.band t.band).domain rate
    let rep : Tag := (E i).lift t.sign t.band
    let crep : trunc.terms → Tag := fun a =>
      ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift
    refine ⟨W, rep, crep, rate, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (C.logarithm t.sign t.band t.band).domain_open rate
    · change (A.test i).input z ∈ (C.logarithm t.sign t.band t.band).domain rate
      exact (hrate z ⟨hzU, hzroom⟩).1
    · exact subset_univ _
    · rfl
    · intro _
      exact ⟨subset_univ _, rfl⟩
    · dsimp only [W]
      exact subset_rfl
    · calc
        (C.logarithm t.sign t.band t.band).tag rate =
            ((E i).logarithm t.sign t.band t.band).lift := htag
        _ = (E i).lift t.sign t.band :=
          (E i).logarithm_lift t.sign t.band t.band
    · intro word
      have hfn : (fun x =>
          ((zeroTailAtlas C).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value rep x -
            ∑ a : trunc.terms,
              Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                ((zeroTailAtlas C).raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).value (crep a) x) =
          fun _ => (0 : ℂ) := by
        funext x
        have hparent :=
          zeroTailRaw_value C t.sign ⟨t.band.castSucc, t.prefixValues⟩ rep x
        have hchild (a : trunc.terms) :=
          zeroTailRaw_value C t.sign (PacketLabel.child t.band t.prefixValues a.val) (crep a) x
        have hsum :
            (∑ a : trunc.terms,
              Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                ((zeroTailAtlas C).raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).value (crep a) x) = 0 := by
          apply Fintype.sum_eq_zero
          intro a
          rw [hchild a, mul_zero]
        exact (congr_arg₂ (· - ·) hparent hsum).trans (sub_zero 0)
      rw [hfn]
      exact (complexIndependentJet_zero word ((A.test i).input z)).symm
  · intro i word hword z hz
    simpa only [norm_zero, one_mul] using (Real.exp_pos _).le

private def zeroTailBounds (C : PacketCore Tag F n b) (p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (back : R.backstep ≤ W.backstep) :
    TailBoundsOn (tailRequested p π R) (zeroTailAtlas C) A E B
      (fun i => zeroTailEval (S := tailRequested p π R) (E i) back) := by
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset
    (zeroTailEval (S := tailRequested p π R) (E i) back).room
  refine {
    constant := 1
    constant_positive := by norm_num
    threshold := B.threshold
    threshold_expressions := B.threshold_expressions
    threshold_base := fun _ he => he
    growth := ?_
    side_growth := ?_
    cap_control := by
      intro i j l hij hjl leading free ε hε
      obtain ⟨U, hU⟩ := A.cap_control i j l hij hjl leading free ε hε
      exact ⟨U, fun q u hu hs => hU q u hu ((sub_le_sub_left back _).trans hs)⟩
    coverage := fun _ _ _ _ _ _ => mem_univ _
    safe_columns := by
      intro i _ _ sign j α word _ z hz _
      change logPlusNorm (0 : ℂ) ≤ _
      rw [logPlusNorm_zero]
      exact mul_nonneg zero_le_one (scale_re_positive (A.test i).geometry le_rfl
        (orig i sign j .band hz.1.1).1).le
    sourceCount := 0
    sourcePrecision := 1
    sourcePrecision_positive := by norm_num
    sources := ?_
    source_count := ?_
    source_precision := ?_
    source_prefactor := ?_
    source_cost := ?_
    lossFactor := 0
    lossFactor_nonnegative := le_rfl
    lossOffset := 0
    lossOffset_nonnegative := le_rfl
    losses := ?_
    join_losses := ?_
    transitionThreshold := B.threshold
    transitionThreshold_expressions := B.threshold_expressions
    transitionConstant := 1
    transition := ?_ }
  · intro i sign j α word _hw z hz
    change logPlusNorm (0 : ℂ) ≤ _
    rw [logPlusNorm_zero]
    exact add_nonneg
      (mul_nonneg zero_le_one (scale_re_positive (A.test i).geometry le_rfl
        (orig i sign j .band hz.1.1).1).le)
      (mul_nonneg zero_le_one (enteringExceptional_nonnegative (A.test i).path j))
  · intro i sign j α word _hw z hz _demand
    change logPlusNorm (0 : ℂ) ≤ _
    rw [logPlusNorm_zero]
    exact mul_nonneg zero_le_one (scale_re_positive (A.test i).geometry le_rfl
      (orig i sign j .fringe hz.1).1).le
  · intro i sign j α _hα word _hw direction
    refine {
      count := 0
      cutoff := Fin.elim0
      source := fun q => Fin.elim0 q
      domain := subset_univ _
      exact_sum := ?_
      root_count := fun _ => rfl }
    intro z hz
    have hjetfn : ∀ w,
        ((zeroTailEval (S := tailRequested p π R) (E i) back).raw sign ⟨j.castSucc, α⟩).jet w =
          fun _ => (0 : ℂ) := fun w => funext (zeroTail_jet (S := tailRequested p π R) (E i) (back := back) sign ⟨j.castSucc, α⟩ w)
    cases direction <;> simp [liftedDefect, hjetfn]
  · intro _ _ _ _ _ _ _ _
    exact le_rfl
  · intro _ _ _ _ _ _ _ _ q
    exact Fin.elim0 q
  · intro _ _ _ _ _ _ _ _ q
    exact Fin.elim0 q
  · intro _ _ _ _ _ _ _ _ q
    exact Fin.elim0 q
  · intro eta c _hEta _hc i sign j z U _hz _hU _hsc sign' α _hα word _hw _hzdom
    change logPlusNorm (0 : ℂ) ≤ _
    rw [logPlusNorm_zero]
    simp
  · intro eta c _hEta _hc i j z _hJ sign l α _hl _hα word _hw _hz _hzdom
    change logPlusNorm (0 : ℂ) ≤ _
    rw [logPlusNorm_zero]
    simp
  · intro t _ht
    exact zeroTail_transition (S := tailRequested p π R) A E (fun i => zeroTailEval (S := tailRequested p π R) (E i) back) t B.threshold

/-- Forgetting demands of the test does not change the domains of the zero tail's evaluation.
Source: 04-calculus.tex:93–109,101–127. -/
theorem zeroTailEval_weaken {C : PacketCore Tag F n b} {S : PacketRequest m n k b}
    {W W' : PacketRequest m n k b} (h : W.Refines W') {T : PacketTest F n b W'}
    (E : PacketEvaluation C T) (back : S.backstep ≤ W.backstep) :
    (zeroTailEval (S := S) (E.weaken h) back).domain =
      (zeroTailEval (S := S) E (back.trans h.2.2.2.2.2.2.2.2.2.2.1)).domain := rfl

/-- Zero-tail bounds retain the input common precision.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127. -/
def zeroTailBoundsOf (C : PacketCore Tag F n b) (p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (back : R.backstep ≤ W.backstep) :
    TailBoundsOn (tailRequested p π R) (zeroTailAtlas C) A E B
      (fun i => zeroTailEval (S := tailRequested p π R) (E i) back) :=
  { zeroTailBounds C p π R A E B back with
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    source_precision := fun _ _ _ _ _ _ _ _ q => Fin.elim0 q
    source_cost := fun _ _ _ _ _ _ _ _ q => Fin.elim0 q }

/-- The literal zero tail with input-relative empty-source metadata.
Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:101–127. -/
def zeroTailCoreOf (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (π : Space p.val) :
    PacketTailCore C D p π (fun _ => liftedConstant Tag (n + k) 0) := by
  classical
  exact {
    atlas := zeroTailAtlas C
    root_eq := fun _ => rfl
    prefix_support := by
      intro _ _ hν _ _
      exact (hν rfl).elim
    formula := fun sign α _ => zeroTail_formula C sign α
    demand := fun R _ => tailRequested p π R
    demand_refines := fun R _ => by
      exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
        fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩
    demand_guarded := fun R _ hG u hu hnone => hG u hu hnone
    demand_loose := fun R _ => {
      retainedJoins := rfl
      derivatives := subset_rfl
      minimumSideWeight := rfl
      maximumJoinEpsilon := rfl
      normalizations := rfl
      jetOrder := le_rfl
      taylorOrder := le_rfl
      backstep := rfl
      angularBufferPowers := rfl
      safeIntervalLength := rfl
      collarWindowConstant := rfl
    }
    demand_raiseSideWeight := fun _ _ _ => rfl
    demand_mono := fun _ _ _ _ h => tailRequested_mono p π h
    demand_itemFits := ⟨ItemDomainLists.empty, fun _ _ _ _ h => tailRequested_itemFits C p π h⟩
    demand_floor := (tailRequested_open_floor C C.labelDomains_open p π).elim fun Lst h =>
      ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    demand_transitions := fun L R _ _ => TransitionOrigins.identity L.transitions R.transitions
    demand_growthExtension := by
      intro L R _ _ h
      rcases h.refines with ⟨hlabels, hjoins, hderivatives, huses, hweight, hepsilon, htrans,
        hnorm, hjet, htaylor, hback, hsmall, hlarge⟩
      refine ⟨⟨?_, hjoins, hderivatives, huses, hweight, hepsilon, htrans, hnorm, hjet, htaylor,
        hback, hsmall, hlarge⟩, h.retainedJoins, h.derivatives, h.maximumJoinEpsilon,
        h.normalizations, h.jetOrder, h.taylorOrder, h.backstep, h.angularBufferPowers,
        h.safeIntervalLength, h.collarWindowConstant⟩
      intro x hx
      simp only [tailRequested, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (hlabels hx)
      · exact Or.inr hx
    evaluate := fun _ _ _ hW _ E => zeroTailEval E hW.2.2.2.2.2.2.2.2.2.2.1
    evaluate_weaken := fun _ _ _ _ hW _ h _ _ E => zeroTailEval_weaken h E hW.2.2.2.2.2.2.2.2.2.2.1
    demand_sameShape := fun _ _ _ _ h => tailRequested_sameShape p π h
    growth_sameShape := fun _ _ _ _ => rfl
    growth := fun _ _ => 1
    growth_raiseSideWeight := fun _ _ _ => rfl
    growthOfBase := by
      intro R _hR W _hW ι A E L _hL K _hExt _hGrowth
      exact zeroTail_labelGrowth (R := W) (L := L) (S := tailRequested p π R) A
        (fun i => zeroTailEval (E i) _hW.2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ _ _ => rfl)
        zero_le_one
    sideNeed := fun _ _ => 0
    sideNeed_raiseSideWeight := fun _ _ _ => rfl
    bounds := fun R _hR _hG W _hW ι A E B _K _hGrowth _hSide =>
      ⟨zeroTailBoundsOf C p π R A E B _hW.2.2.2.2.2.2.2.2.2.2.1⟩
  }

/-- The literal zero tail has the zero array. -/
theorem zeroTailCoreOf_array (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) : (zeroTailCoreOf C D p π).atlas.tree.array = 0 := rfl

/-- The literal zero tail retains both derivative orders. -/
theorem zeroTailCoreOf_keepsOrders (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) : (zeroTailCoreOf C D p π).KeepsOrders :=
  fun _ _ => ⟨rfl, rfl⟩

/-- The zero function is a tail under every prefix, with the zero tree (the array
vanishes; the children are as for any constant).
Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:101–127. -/
theorem tailZero_exists (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (π : Space p.val) :
    ∃ T : PacketTailCore C D p π (fun _ => liftedConstant Tag (n + k) 0),
      T.atlas.tree.array = 0 ∧ T.KeepsOrders := by
  exact ⟨zeroTailCoreOf C D p π, zeroTailCoreOf_array C D p π,
    zeroTailCoreOf_keepsOrders C D p π⟩

end Hilbert16.OwningSymbols
