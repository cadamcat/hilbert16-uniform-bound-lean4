import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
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
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Constant tails

Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open Hilbert16.Retest
open Classical Set Filter
open scoped Classical BigOperators Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def constTailCoord {p : Fin m} (π : Space p.val) (i : ℕ) (_hi : i < m) : ℝ :=
  if h : i < p.val then π ⟨i, h⟩ else 0

private def constTailPath (p : Fin m) (π : Space p.val) : Space m :=
  fun j => constTailCoord π j.val j.isLt

private def constTailPrefix (p : Fin m) (π : Space p.val) (j : Fin m) : Space j.val :=
  fun i => constTailCoord π i.val (lt_trans i.isLt j.isLt)

private def constTailOnPath (p : Fin m) (π : Space p.val) (α : PacketLabel m) : Prop :=
  p.val ≤ α.1.val ∧
    ∀ i : Fin α.1.val,
      α.2 i = constTailCoord π i.val
        (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ α.1.isLt))

private def constTailValue (p : Fin m) (π : Space p.val) (c : ℂ) (α : PacketLabel m) : ℂ :=
  if constTailOnPath p π α then c else 0

private theorem constTailCoord_zero_of_ge {p : Fin m} (π : Space p.val)
    {i : ℕ} (hi : i < m) (hge : p.val ≤ i) : constTailCoord π i hi = 0 := by
  unfold constTailCoord
  rw [dite_eq_right (not_lt_of_ge hge)]

private theorem constTail_takePrefix (p : Fin m) (π : Space p.val) (j : Fin m) :
    PacketLabel.takePrefix (constTailPath p π) j = constTailPrefix p π j := by
  funext i
  rfl

private theorem constTail_tailRoot_onPath (p : Fin m) (π : Space p.val) :
    constTailOnPath p π ⟨p.castSucc, π⟩ := by
  refine ⟨le_rfl, ?_⟩
  intro i
  have hi : i.val < p.val := i.isLt
  show π i = constTailCoord π i.val _
  unfold constTailCoord
  rw [dite_eq_left hi]
  exact congrArg π (Fin.eta i hi).symm

private theorem constTail_tailRoot_value (p : Fin m) (π : Space p.val) (c : ℂ) :
    constTailValue p π c ⟨p.castSucc, π⟩ = c := by
  rw [constTailValue, ite_eq_left (constTail_tailRoot_onPath p π)]

private theorem constTail_rootValue (p : Fin m) (π : Space p.val) (c : ℂ) :
    constTailValue p π c (PacketLabel.root m) =
      if p.val = 0 then c else 0 := by
  by_cases hp : p.val = 0
  · rw [ite_eq_left hp, constTailValue]
    have hon : constTailOnPath p π (PacketLabel.root m) := by
      refine ⟨?_, ?_⟩
      · change p.val ≤ 0
        rw [hp]
      · intro i
        exact Fin.elim0 i
    rw [ite_eq_left hon]
  · rw [ite_eq_right hp, constTailValue]
    have hnot : ¬ constTailOnPath p π (PacketLabel.root m) := by
      intro hon
      exact hp (Nat.eq_zero_of_le_zero (by simpa [PacketLabel.root] using hon.1))
    rw [ite_eq_right hnot]

private theorem constTail_leaf_onPath_iff (p : Fin m) (π : Space p.val) (ν : Space m) :
    constTailOnPath p π (PacketLabel.leaf m ν) ↔ ν = constTailPath p π := by
  constructor
  · intro hon
    funext j
    have hj := hon.2 j
    simpa [PacketLabel.leaf, constTailPath] using hj
  · intro hν
    refine ⟨Nat.le_of_lt p.isLt, ?_⟩
    intro j
    rw [hν]
    rfl

private theorem constTail_leaf_value (p : Fin m) (π : Space p.val) (c : ℂ) (ν : Space m) :
    constTailValue p π c (PacketLabel.leaf m ν) =
      if ν = constTailPath p π then c else 0 := by
  by_cases hν : ν = constTailPath p π
  · rw [ite_eq_left hν, constTailValue, ite_eq_left ((constTail_leaf_onPath_iff p π ν).mpr hν)]
  · rw [ite_eq_right hν, constTailValue, ite_eq_right ((constTail_leaf_onPath_iff p π ν).not.mpr hν)]

private theorem constTail_band_onPath (p : Fin m) (π : Space p.val)
    (j : Fin m) (α : Space j.val) (hj : p.val ≤ j.val)
    (hα : α = constTailPrefix p π j) :
    constTailOnPath p π ⟨j.castSucc, α⟩ := by
  refine ⟨hj, ?_⟩
  intro i
  rw [hα]
  rfl

private theorem constTail_band_not (p : Fin m) (π : Space p.val)
    (j : Fin m) (α : Space j.val) (hα : α ≠ constTailPrefix p π j) :
    ¬ constTailOnPath p π ⟨j.castSucc, α⟩ := by
  intro hon
  apply hα
  funext i
  simpa [constTailPrefix] using hon.2 i

private theorem constTail_band_value_pos (p : Fin m) (π : Space p.val) (c : ℂ)
    (j : Fin m) (α : Space j.val) (hj : p.val ≤ j.val)
    (hα : α = constTailPrefix p π j) :
    constTailValue p π c ⟨j.castSucc, α⟩ = c := by
  rw [constTailValue, ite_eq_left (constTail_band_onPath p π j α hj hα)]

private theorem constTail_band_value_neg (p : Fin m) (π : Space p.val) (c : ℂ)
    (j : Fin m) (α : Space j.val) (hα : α ≠ constTailPrefix p π j) :
    constTailValue p π c ⟨j.castSucc, α⟩ = 0 := by
  rw [constTailValue, ite_eq_right (constTail_band_not p π j α hα)]

private theorem constTail_onPath_child {p : Fin m} {π : Space p.val}
    {j : Fin m} {α : Space j.val} {a : ℝ}
    (hon : constTailOnPath p π (PacketLabel.child j α a)) :
    α = constTailPrefix p π j ∧ a = constTailCoord π j.val j.isLt := by
  refine ⟨?_, ?_⟩
  · funext i
    have hi := hon.2 (Fin.castSucc i)
    simp only [PacketLabel.child, Fin.snoc_castSucc] at hi
    simpa [constTailPrefix] using hi
  · have hi := hon.2 (Fin.last j.val)
    simp only [PacketLabel.child, Fin.snoc_last] at hi
    simpa using hi

private theorem constTail_zeroChild_onPath (p : Fin m) (π : Space p.val)
    (j : Fin m) (α : Space j.val) (hj : p.val ≤ j.val)
    (hα : α = constTailPrefix p π j) :
    constTailOnPath p π (PacketLabel.child j α 0) := by
  refine ⟨Nat.le_trans hj (Nat.le_succ j.val), ?_⟩
  intro i
  rw [hα]
  cases i using Fin.lastCases with
  | cast i =>
    simp only [PacketLabel.child, Fin.snoc_castSucc, constTailPrefix]
    rfl
  | last =>
    simp only [PacketLabel.child, Fin.snoc_last, constTailCoord, Fin.val_last]
    split_ifs with hlt
    · exact absurd hlt (not_lt_of_ge hj)
    · rfl

private theorem constTail_zeroChild_value (p : Fin m) (π : Space p.val) (c : ℂ)
    (j : Fin m) (α : Space j.val) (hj : p.val ≤ j.val)
    (hα : α = constTailPrefix p π j) :
    constTailValue p π c (PacketLabel.child j α 0) = c := by
  rw [constTailValue, ite_eq_left (constTail_zeroChild_onPath p π j α hj hα)]

private def constTailChildren (p : Fin m) (π : Space p.val) :
    Bool → (j : Fin m) → Space j.val → Set ℝ :=
  fun _ j α => {a | α = constTailPrefix p π j ∧ a = constTailCoord π j.val j.isLt}

private theorem constTail_children_of_ge (p : Fin m) (π : Space p.val)
    (sign : Bool) (j : Fin m) (α : Space j.val) (hj : p.val ≤ j.val) :
    constTailChildren p π sign j α =
      if α = constTailPrefix p π j then ({0} : Set ℝ) else ∅ := by
  ext a
  by_cases hα : α = constTailPrefix p π j
  · rw [ite_eq_left hα]
    unfold constTailChildren
    constructor
    · rintro ⟨_, hcoord⟩
      rw [constTailCoord_zero_of_ge π j.isLt hj] at hcoord
      exact hcoord
    · intro ha
      have ha0 : a = 0 := (Set.mem_singleton_iff).mp ha
      rw [ha0]
      exact ⟨hα, (constTailCoord_zero_of_ge π j.isLt hj).symm⟩
  · rw [ite_eq_right hα]
    unfold constTailChildren
    constructor
    · rintro ⟨hα', _⟩
      exact hα hα'
    · intro ha
      exact absurd ha (Set.notMem_empty a)

private def constTailGerm (c : ℂ) : ComplexOrdinaryGerm b :=
  ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const

private def constTailTree (p : Fin m) (π : Space p.val) (c : ℂ) : PacketTree m n b where
  children := constTailChildren p π
  children_left_finite := by
    intro _ j α _
    refine (Set.finite_singleton (constTailCoord π j.val j.isLt)).subset ?_
    intro a ha
    exact ha.1.2
  array := fun _ =>
    { coeff := (HahnSeries.single (exponentOfCoordinates m (constTailPath p π))
        (constTailGerm c)).coeff
      prefixLeftFinite :=
        (PrefixLeftFinite.of_finite
          (Set.finite_singleton (exponentOfCoordinates m (constTailPath p π)))).mono
          HahnSeries.support_single_subset }
  absent_leaf := by
    intro sign ν j hout
    have hne : ν ≠ constTailPath p π := by
      intro hν
      apply hout
      rw [hν, constTail_takePrefix p π j]
      show constTailPath p π j ∈ constTailChildren p π sign j (constTailPrefix p π j)
      exact ⟨rfl, rfl⟩
    exact HahnSeries.coeff_single_of_ne
      (fun h => hne ((exponentCoordinateEquiv m).injective h))

private def constTailCoefficient (p : Fin m) (π : Space p.val) (c : ℂ)
    (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b
      (((constTailTree p π c).array sign).coeff (exponentOfCoordinates m ν)) where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => if ν = constTailPath p π then c else 0
  analytic := by
    by_cases hν : ν = constTailPath p π
    · have hfun : (fun _ : ComplexSpace n => if ν = constTailPath p π then c else 0) =
          fun _ => c := by
        funext _
        rw [ite_eq_left hν]
      rw [hfun]
      exact analyticOnNhd_const
    · have hfun : (fun _ : ComplexSpace n => if ν = constTailPath p π then c else 0) =
          fun _ => (0 : ℂ) := by
        funext _
        rw [ite_eq_right hν]
      rw [hfun]
      exact analyticOnNhd_const
  coefficient_germ := by
    by_cases hν : ν = constTailPath p π
    · have hcoeff : ((constTailTree (n := n) (b := b) p π c).array sign).coeff
          (exponentOfCoordinates m ν) = constTailGerm (n := n) (b := b) c := by
        rw [hν]
        exact HahnSeries.coeff_single_same _ _
      rw [hcoeff]
      have hval : (fun t : Space n =>
          (fun _ : ComplexSpace n => if ν = constTailPath p π then c else 0)
            (fun j => (t j : ℂ))) = fun _ : Space n => c := by
        funext _
        rw [ite_eq_left hν]
      show ((fun t : Space n =>
          (fun _ : ComplexSpace n => if ν = constTailPath p π then c else 0)
            (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = _
      rw [hval]
      rfl
    · have hne : exponentOfCoordinates m ν ≠ exponentOfCoordinates m (constTailPath p π) :=
        fun h => hν ((exponentCoordinateEquiv m).injective h)
      have hcoeff : ((constTailTree (n := n) (b := b) p π c).array sign).coeff
          (exponentOfCoordinates m ν) = 0 :=
        HahnSeries.coeff_single_of_ne hne
      rw [hcoeff]
      have hval : (fun t : Space n =>
          (fun _ : ComplexSpace n => if ν = constTailPath p π then c else 0)
            (fun j => (t j : ℂ))) = fun _ : Space n => (0 : ℂ) := by
        funext _
        rw [ite_eq_right hν]
      show ((fun t : Space n =>
          (fun _ : ComplexSpace n => if ν = constTailPath p π then c else 0)
            (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = _
      rw [hval]
      rfl

private def constTailRaw (p : Fin m) (π : Space p.val) (c : ℂ) (α : PacketLabel m) :
    LiftedFunction Tag (n + k) :=
  liftedConstant Tag (n + k) (constTailValue p π c α)

private def constTailCentral (p : Fin m) (c : ℂ) : LiftedFunction Tag (n + k) :=
  liftedConstant Tag (n + k) (if p.val = 0 then c else 0)

private theorem constTail_absent_value (p : Fin m) (π : Space p.val) (c : ℂ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (ha : a ∉ constTailChildren p π sign j α) :
    constTailValue p π c (PacketLabel.child j α a) = 0 := by
  have hnot : ¬ constTailOnPath p π (PacketLabel.child j α a) := by
    intro hon
    exact ha (constTail_onPath_child hon)
  rw [constTailValue, ite_eq_right hnot]

private def constTailAtlas (p : Fin m) (π : Space p.val) (c : ℂ) :
    PacketAtlas Tag F n b where
  tree := constTailTree p π c
  raw := fun _ α => constTailRaw p π c α
  raw_independent := by
    intro _ _ _ _ _ _ _ _ _
    rfl
  central := constTailCentral p c
  central_holomorphic := fun _ => analyticOnNhd_const
  root_coverage := by
    intro _ r _ _
    exact ⟨⟨r, Set.mem_univ _, rfl⟩⟩
  root_identity := by
    intro _ _ _ r s
    have hr : r.value = constTailValue p π c (PacketLabel.root m) := rfl
    have hs : s.value = if p.val = 0 then c else 0 := rfl
    rw [hr, hs]
    exact constTail_rootValue p π c
  coefficient := fun sign ν => constTailCoefficient p π c sign ν
  terminal_identity := by
    intro _ ν r x _ _
    have hr : (constTailRaw p π c (PacketLabel.leaf m ν)).value r x =
        constTailValue p π c (PacketLabel.leaf m ν) := rfl
    rw [hr, constTail_leaf_value p π c ν]
    rfl
  absent_raw := by
    intro sign j α a ha r x _
    have hr : (constTailRaw p π c (PacketLabel.child j α a)).value r x =
        constTailValue p π c (PacketLabel.child j α a) := rfl
    rw [hr]
    exact constTail_absent_value p π c sign j α a ha

private theorem constTail_prefix_support (p : Fin m) (π : Space p.val) (c : ℂ)
    (sign : Bool) (ν : Retest.FlagExponent m)
    (hν : ((constTailAtlas (Tag := Tag) (n := n) (k := k) (F := F) (b := b) p π c).tree.array
        sign).coeff ν ≠ 0)
    (j : Fin m) (hj : j.val < p.val) :
    exponentCoordinates m ν j = π ⟨j.val, hj⟩ := by
  have hcoeff :
      ((constTailAtlas (Tag := Tag) (n := n) (k := k) (F := F) (b := b) p π c).tree.array
          sign).coeff ν =
        (HahnSeries.single (exponentOfCoordinates m (constTailPath p π))
          (constTailGerm (n := n) (b := b) c)).coeff ν := rfl
  have hmem : ν ∈ HahnSeries.support (HahnSeries.single
      (exponentOfCoordinates m (constTailPath p π))
      (constTailGerm (n := n) (b := b) c)) :=
    (HahnSeries.mem_support _ _).mpr (hcoeff ▸ hν)
  have hνeq : ν = exponentOfCoordinates m (constTailPath p π) :=
    HahnSeries.eq_of_mem_support_single hmem
  rw [hνeq, exponentCoordinates_ofCoordinates]
  unfold constTailPath constTailCoord
  rw [dite_eq_left hj]

private def constTailJet {d : ℕ} (v : ℂ) : List (ComplexDerivativeSlot d) → ℂ
  | [] => v
  | _ :: _ => 0

private theorem complexIndependentJet_const {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) (v : ℂ) :
    complexIndependentJet word (fun _ : ComplexSpace d => v) = fun _ => constTailJet v word := by
  induction word with
  | nil => rfl
  | cons _ rest ih =>
    funext x
    simp only [complexIndependentJet, constTailJet]
    rw [ih, fderiv_const_apply]
    exact zero_apply _

private theorem logPlusNorm_nonneg (z : ℂ) : 0 ≤ logPlusNorm z :=
  Real.log_nonneg (le_max_left 1 ‖z‖)

private theorem logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  unfold logPlusNorm
  rw [norm_zero]
  have hmax : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  rw [hmax, Real.log_one]

private theorem constTail_jet_log_le (p : Fin m) (π : Space p.val) (c : ℂ)
    (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) :
    logPlusNorm (constTailJet (constTailValue p π c α) word) ≤ logPlusNorm c := by
  cases word with
  | nil =>
    by_cases hon : constTailOnPath p π α
    · rw [constTailValue, ite_eq_left hon]
      simp only [constTailJet]
      exact le_rfl
    · rw [constTailValue, ite_eq_right hon]
      simp only [constTailJet]
      rw [logPlusNorm_zero]
      exact logPlusNorm_nonneg c
  | cons _ _ =>
    simp only [constTailJet, logPlusNorm_zero]
    exact logPlusNorm_nonneg c

private def constTailPick (p : Fin m) (α : PacketLabel m) : Fin m :=
  if h : α.1.val < m then ⟨α.1.val, h⟩ else p

private theorem constTailPick_castSucc (p : Fin m) (j : Fin m) (α : Space j.val) :
    constTailPick p ⟨j.castSucc, α⟩ = j := by
  have hlt : (j.castSucc).val < m := j.isLt
  unfold constTailPick
  rw [dite_eq_left hlt]
  apply Fin.ext
  rfl

private def constTailTag {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {C : PacketCore Tag F n b} (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) : Tag :=
  if h : α.1.val < m then E.lift sign ⟨α.1.val, h⟩ else E.terminalLift sign

private theorem constTailTag_castSucc {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {C : PacketCore Tag F n b} (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val) :
    constTailTag E sign ⟨j.castSucc, α⟩ = E.lift sign j := by
  have hlt : (j.castSucc).val < m := j.isLt
  unfold constTailTag
  rw [dite_eq_left hlt]
  apply congrArg (E.lift sign)
  apply Fin.ext
  rfl

private theorem constTailTag_leaf {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {C : PacketCore Tag F n b} (E : PacketEvaluation C T) (sign : Bool) (ν : Space m) :
    constTailTag E sign (PacketLabel.leaf m ν) = E.terminalLift sign := by
  have hnot : ¬ (PacketLabel.leaf m ν).1.val < m := not_lt_of_ge le_rfl
  unfold constTailTag
  rw [dite_eq_right hnot]

/-- The constant tail uses the given determinations on the full requested interval.
See 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,95–109,356–402. -/
private def constTailEval {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (C : PacketCore Tag F n b) (p : Fin m) (π : Space p.val) (c : ℂ)
    (S0 : PacketRequest m n k b) (E : PacketEvaluation C T) (back : S0.backstep ≤ W.backstep) :
    TailEvalOn (tailRequested p π S0) (constTailAtlas p π c) E where
  room := T.tailRoom_of_backstep back
  coverageThreshold := ⟨[]⟩
  coverage_ready := Filter.Eventually.of_forall fun _ _ he => by cases he
  domain := fun _ _ => Set.univ
  domain_open := fun _ _ => isOpen_univ
  terminal_lift := fun sign ν => constTailTag_leaf E sign ν
  raw := fun sign α =>
    { lift := constTailTag E sign α
      jet := fun word _ => constTailJet (constTailValue p π c α) word
      locally_represented := by
        intro z hz
        refine ⟨Set.univ, constTailTag E sign α, isOpen_univ, hz, rfl, ?_⟩
        intro w _
        refine ⟨Set.mem_univ _, ?_⟩
        intro word
        have hjet := congrFun (complexIndependentJet_const word (constTailValue p π c α))
          (T.input w)
        simpa [constTailAtlas, constTailRaw, liftedConstant] using hjet.symm }
  lift := fun sign j α => constTailTag_castSucc E sign j α
  requested := fun _ _ _ _ => subset_univ _
  domain_uses := fun _ _ _ _ => subset_univ _

private theorem constTail_formula (C : PacketCore Tag F n b)
    (p : Fin m) (π : Space p.val) (c : ℂ) (sign : Bool) (α : PacketLabel m) :
    ∃ f : PacketFormula C, LocalPacketFormula C
      ((constTailAtlas (Tag := Tag) (n := n) (k := k) (F := F) (b := b) p π c).raw sign α) f := by
  refine ⟨PacketFormula.constant (constTailValue p π c α), ?_⟩
  refine ⟨?_⟩
  intro r x hx
  refine ⟨Set.univ, fun _ _ => 0, isOpen_univ, hx, subset_univ _, ?_, ?_, ?_⟩
  · intro a ha
    have : a ∈ ([] : List (PacketAtom C)) := by simpa [PacketFormula.atoms] using ha
    cases this
  · intro _ _
    trivial
  · intro _ _
    rfl

private def constTailK (c : ℂ) : ℝ := max 1 (logPlusNorm c)

private theorem constTailK_pos (c : ℂ) : 0 < constTailK c :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private theorem constTailK_nonneg (c : ℂ) : 0 ≤ constTailK c :=
  le_of_lt (constTailK_pos c)

private theorem constTailK_log (c : ℂ) : logPlusNorm c ≤ constTailK c :=
  le_max_right _ _

private def constTailLogBound (Bnd : ℕ) : ℝ :=
  (Nat.factorial (Bnd + 1) : ℝ) * (2 : ℝ) ^ Bnd

private theorem constTailLogBound_ge_one (Bnd : ℕ) : 1 ≤ constTailLogBound Bnd := by
  have hfac1 : (1 : ℝ) ≤ (Nat.factorial (Bnd + 1) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (Bnd + 1))
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ Bnd := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) Bnd
    simpa using h
  have hfac0 : (0 : ℝ) ≤ (Nat.factorial (Bnd + 1) : ℝ) := by
    exact_mod_cast Nat.zero_le (Nat.factorial (Bnd + 1))
  unfold constTailLogBound
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (Nat.factorial (Bnd + 1) : ℝ) * (2 : ℝ) ^ Bnd :=
      mul_le_mul hfac1 hpow1 (by norm_num) hfac0

private theorem constTail_exp_ge_pow (B : ℕ) {f : ℝ}
    (hf : constTailLogBound B ≤ f) : (1 + f) ^ B ≤ Real.exp f := by
  have hone : (1 : ℝ) ≤ f := (constTailLogBound_ge_one B).trans hf
  have hf0 : 0 ≤ f := le_trans zero_le_one hone
  have h2f : 1 + f ≤ 2 * f := by
    linarith
  have hpow : (1 + f) ^ B ≤ (2 * f) ^ B :=
    pow_le_pow_left₀ (add_nonneg zero_le_one hf0) h2f B
  have hmulp : (2 * f) ^ B = (2 : ℝ) ^ B * f ^ B := mul_pow 2 f B
  have hdiv : (2 : ℝ) ^ B * f ^ B ≤ f ^ (B + 1) / (Nat.factorial (B + 1) : ℝ) := by
    have hpos : (0 : ℝ) < (Nat.factorial (B + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (B + 1)
    rw [le_div_iff₀ hpos]
    have hfB : 0 ≤ f ^ B := pow_nonneg hf0 B
    calc (2 : ℝ) ^ B * f ^ B * (Nat.factorial (B + 1) : ℝ)
        = f ^ B * ((Nat.factorial (B + 1) : ℝ) * (2 : ℝ) ^ B) := by ring
      _ ≤ f ^ B * f := by
        rw [mul_comm (Nat.factorial (B + 1) : ℝ) ((2 : ℝ) ^ B)]
        exact mul_le_mul_of_nonneg_left (by simpa [constTailLogBound, mul_comm] using hf) hfB
      _ = f ^ (B + 1) := by rw [← pow_succ]
  have hexp : f ^ (B + 1) / (Nat.factorial (B + 1) : ℝ) ≤ Real.exp f :=
    Real.pow_div_factorial_le_exp f hf0 (B + 1)
  calc (1 + f) ^ B ≤ (2 * f) ^ B := hpow
    _ = (2 : ℝ) ^ B * f ^ B := hmulp
    _ ≤ f ^ (B + 1) / (Nat.factorial (B + 1) : ℝ) := hdiv
    _ ≤ Real.exp f := hexp

private theorem constTail_scale_ge_one {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).domain)
    {Bnd : ℕ} (hB : G.bufferPower ≤ Bnd)
    (hf : constTailLogBound Bnd ≤ P.referenceLog j z.re) :
    1 ≤ ((G.determination sign j).scale j z).re := by
  set f := P.referenceLog j z.re with hfdef
  have hf1 : (1 : ℝ) ≤ f := (constTailLogBound_ge_one Bnd).trans hf
  have hf0 : 0 ≤ f := le_trans zero_le_one hf1
  have honef : (1 : ℝ) ≤ 1 + f := le_add_of_nonneg_right hf0
  have hpos : 0 < 1 + f := lt_of_lt_of_le zero_lt_one honef
  have hpowle : (1 + f) ^ G.bufferPower ≤ (1 + f) ^ Bnd :=
    pow_le_pow_right₀ honef hB
  have hexp : (1 + f) ^ Bnd ≤ Real.exp f := constTail_exp_ge_pow Bnd hf
  have h1 : 1 ≤ Real.exp f / (1 + f) ^ Bnd := by
    rw [le_div_iff₀ (pow_pos hpos _), one_mul]
    exact hexp
  have hcmp : Real.exp f / (1 + f) ^ Bnd ≤ Real.exp f / (1 + f) ^ G.bufferPower :=
    div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos hpos _) hpowle
  have hret := G.retained_buffer sign j j z le_rfl hz
  rw [show P.scale j z.re = Real.exp f from rfl, hfdef.symm] at hret
  exact (h1.trans hcmp).trans hret

private theorem constTail_entering_nonneg (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · unfold FreePath.exceptional
    split
    · exact zero_le_one
    · rename_i x hx
      have hpos : 0 < x := P.uncapped_positive _ x hx
      exact Real.log_nonneg (by linarith)
  · exact le_rfl

private def constTailComparisons (Bnd : ℕ) : List (RateExpression m × ℝ) :=
  List.ofFn (fun j : Fin m => (RateExpression.logarithm j, constTailLogBound Bnd))

private theorem constTailComparisons_mem (Bnd : ℕ) (j : Fin m) :
    (RateExpression.logarithm j, constTailLogBound Bnd) ∈ constTailComparisons Bnd :=
  List.mem_ofFn.mpr ⟨j, rfl⟩

private def constTailThreshold (base : List (RateExpression m × ℝ)) (Bnd : ℕ) :
    RateThreshold m where
  comparisons := base ++ constTailComparisons Bnd

private theorem constTail_log_mem (base : List (RateExpression m × ℝ)) (Bnd : ℕ) (j : Fin m) :
    (RateExpression.logarithm j, constTailLogBound Bnd) ∈
      (constTailThreshold base Bnd).comparisons :=
  List.mem_append_right _ (constTailComparisons_mem Bnd j)

private theorem constTail_ready_log {P : FreePath F} {H : RateThreshold m}
    {Bnd : ℕ} {j : Fin m} {u : ℝ} (hready : H.Ready P u)
    (hmem : (RateExpression.logarithm j, constTailLogBound Bnd) ∈ H.comparisons) :
    constTailLogBound Bnd ≤ P.referenceLog j u := by
  have hf := hready _ hmem
  simpa [RateExpression.eval] using hf

private theorem constTail_domain_bound {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (i : ι)
    (p : Fin m) (π : Space p.val) (c : ℂ) (H : RateThreshold m)
    {sign : Bool} {j : Fin m} {α : PacketLabel m} {word : List (ComplexDerivativeSlot (n + k))}
    {z : ℂ} (hz : z ∈ (((A.test i).geometry.room sign j).domain))
    (hready : H.Ready (A.test i).path z.re)
    (hmem : (RateExpression.logarithm j, constTailLogBound A.bufferBound) ∈ H.comparisons) :
    logPlusNorm (constTailJet (constTailValue p π c α) word) ≤
      constTailK c * ((((A.test i).geometry.determination sign j).scale j z).re) := by
  have hlog := (constTail_jet_log_le p π c α word).trans (constTailK_log c)
  have hscale : 1 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
    constTail_scale_ge_one (A.test i).geometry hz (A.buffer_bound i)
      (constTail_ready_log hready hmem)
  exact hlog.trans (le_mul_of_one_le_right (constTailK_nonneg c) hscale)

private theorem constTail_below_bound {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (i : ι)
    (p : Fin m) (π : Space p.val) (c : ℂ) (H : RateThreshold m)
    {sign : Bool} {j : Fin m} {α : PacketLabel m} {word : List (ComplexDerivativeSlot (n + k))}
    {z : ℂ} (hz : z ∈ (((A.test i).geometry.room sign j).belowSide))
    (hready : H.Ready (A.test i).path z.re)
    (hmem : (RateExpression.logarithm j, constTailLogBound A.bufferBound) ∈ H.comparisons) :
    logPlusNorm (constTailJet (constTailValue p π c α) word) ≤
      constTailK c * ((((A.test i).geometry.determination sign j).scale j z).re) +
        constTailK c * (A.test i).path.enteringExceptional j := by
  have hmain : logPlusNorm (constTailJet (constTailValue p π c α) word) ≤
      constTailK c * (((A.test i).geometry.determination sign j).scale j z).re :=
    constTail_domain_bound A i p π c H (α := α) (word := word)
      (BandRoom.belowSide_subset_domain _ hz) hready hmem
  exact hmain.trans (le_add_of_nonneg_right
    (mul_nonneg (constTailK_nonneg c) (constTail_entering_nonneg (A.test i).path j)))

private theorem constTail_demand_growth (p : Fin m) (π : Space p.val)
    (L R : PacketRequest m n k b) (_hL : PrefixTailRequest p π L)
    (_hR : PrefixTailRequest p π R) (h : L.GrowthExtension R) :
    (tailRequested p π L).GrowthExtension (tailRequested p π R) := by
  obtain ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg⟩ := h.refines
  refine ⟨⟨?_, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg⟩,
    h.retainedJoins, h.derivatives, h.maximumJoinEpsilon, h.normalizations, h.jetOrder,
    h.taylorOrder, h.backstep, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_left _ (hl hx)
  · exact Finset.mem_union_right _ hx

private def constTailTerms (p : Fin m) (π : Space p.val) (t : TransitionRequest m) : Finset ℝ :=
  if t.prefixValues = constTailPrefix p π t.band then {0} else ∅

private theorem subtype_sum_singleton {s : Finset ℝ} (hs : s = ({0} : Finset ℝ)) (f : ℝ → ℂ) :
    (∑ a : {x // x ∈ s}, f a.1) = f 0 := by
  subst hs
  letI : Unique {x // x ∈ ({0} : Finset ℝ)} :=
    { default := ⟨0, Finset.mem_singleton_self (0 : ℝ)⟩
      uniq := fun a => Subtype.ext (Finset.mem_singleton.mp a.property) }
  rw [Fintype.sum_unique]
  rfl

private theorem subtype_sum_empty {s : Finset ℝ} (hs : s = (∅ : Finset ℝ)) (f : ℝ → ℂ) :
    (∑ a : {x // x ∈ s}, f a.1) = 0 := by
  rw [Finset.sum_coe_sort, hs, Finset.sum_empty]

private theorem constTail_integrand_zero (p : Fin m) (π : Space p.val) (c : ℂ)
    {t : TransitionRequest m} (hj : p.val ≤ t.band.val) (logv : ℂ) :
    constTailValue p π c ⟨t.band.castSucc, t.prefixValues⟩ -
      (∑ a : {x // x ∈ constTailTerms p π t},
        Complex.exp (-(a.1 : ℂ) * Complex.exp logv) *
          constTailValue p π c (PacketLabel.child t.band t.prefixValues a.1)) = 0 := by
  by_cases hα : t.prefixValues = constTailPrefix p π t.band
  · have hterms : constTailTerms p π t = {0} := by
      unfold constTailTerms
      rw [ite_eq_left hα]
    rw [subtype_sum_singleton hterms (fun a =>
      Complex.exp (-(a : ℂ) * Complex.exp logv) *
        constTailValue p π c (PacketLabel.child t.band t.prefixValues a))]
    rw [constTail_band_value_pos p π c t.band t.prefixValues hj hα,
      constTail_zeroChild_value p π c t.band t.prefixValues hj hα,
      Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, sub_self]
  · have hterms : constTailTerms p π t = ∅ := by
      unfold constTailTerms
      rw [ite_eq_right hα]
    rw [subtype_sum_empty hterms (fun a =>
      Complex.exp (-(a : ℂ) * Complex.exp logv) *
        constTailValue p π c (PacketLabel.child t.band t.prefixValues a)), sub_zero]
    exact constTail_band_value_neg p π c t.band t.prefixValues hα

private def constTailTrunc (p : Fin m) (π : Space p.val) (c : ℂ)
    (t : TransitionRequest m) (hj : p.val ≤ t.band.val) :
    PrefixTruncation (constTailTree (n := n) (b := b) p π c)
      t.sign t.band t.prefixValues t.budget where
  cutoff := max 0 t.budget + 1
  deeper := lt_of_le_of_lt (le_max_right (0 : ℝ) t.budget) (lt_add_one _)
  terms := constTailTerms p π t
  exact_terms := by
    intro a
    by_cases hα : t.prefixValues = constTailPrefix p π t.band
    · rw [show (constTailTree (n := n) (b := b) p π c).children t.sign t.band t.prefixValues =
          constTailChildren p π t.sign t.band t.prefixValues from rfl,
        constTail_children_of_ge p π t.sign t.band t.prefixValues hj, ite_eq_left hα]
      have hterms : constTailTerms p π t = {0} := by
        unfold constTailTerms
        rw [ite_eq_left hα]
      rw [hterms]
      constructor
      · intro ha
        have ha0 : a = 0 := Finset.mem_singleton.mp ha
        refine ⟨?_, ?_⟩
        · rw [ha0]
          exact (Set.mem_singleton_iff).mpr rfl
        · rw [ha0]
          exact lt_of_le_of_lt (le_max_left (0 : ℝ) t.budget) (lt_add_one _)
      · intro ha
        have ha0 : a = 0 := Set.mem_singleton_iff.mp ha.1
        rw [ha0]
        exact Finset.mem_singleton_self _
    · rw [show (constTailTree (n := n) (b := b) p π c).children t.sign t.band t.prefixValues =
          constTailChildren p π t.sign t.band t.prefixValues from rfl,
        constTail_children_of_ge p π t.sign t.band t.prefixValues hj, ite_eq_right hα]
      have hterms : constTailTerms p π t = ∅ := by
        unfold constTailTerms
        rw [ite_eq_right hα]
      rw [hterms]
      constructor
      · intro ha
        exact absurd ha (Finset.notMem_empty _)
      · intro ha
        exact absurd ha.1 (Set.notMem_empty _)

private def constTailTransition {W : PacketRequest m n k b} {ι : Type}
    (C : PacketCore Tag F n b) (p : Fin m) (π : Space p.val) (c : ℂ)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (back : R.backstep ≤ W.backstep)
    (t : TransitionRequest m) (ht : t ∈ (tailRequested p π R).transitions) :
    TailTransitionOn (tailRequested p π R) (constTailAtlas p π c) A E
      (fun i => constTailEval C p π c R (E i) back) t { comparisons := [] } 1 := by
  have hj : p.val ≤ t.band.val := Fin.le_iff_val_le_val.mp (hR.2 t ht).1
  exact {
  truncation := constTailTrunc p π c t hj
  truncation_terms := by
    intro a ha
    have haTerms : a ∈ constTailTerms p π t := by simpa [constTailTrunc] using ha
    by_cases hα : t.prefixValues = constTailPrefix p π t.band
    · have hterms : constTailTerms p π t = {0} := by
        unfold constTailTerms
        rw [ite_eq_left hα]
      rw [hterms] at haTerms
      rw [Finset.mem_singleton.mp haTerms]
      exact lt_of_le_of_lt (le_max_left (0 : ℝ) t.budget) (lt_add_one _)
    · have hterms : constTailTerms p π t = ∅ := by
        unfold constTailTerms
        rw [ite_eq_right hα]
      rw [hterms] at haTerms
      exact absurd haTerms (Finset.notMem_empty _)
  remainder := fun _ _ _ => 0
  local_remainder := by
    intro i z hz
    have hzdom : z ∈ ((A.test i).geometry.room t.sign t.band).domain :=
      ((A.test i).ownerRegion_onTail_subset
        (constTailEval C p π c R (E i) back).room t.sign t.band .fringe hz.1).1
    obtain ⟨W0, rate, hW0, hz0, htag, hloc⟩ :=
      ((E i).logarithm t.sign t.band t.band).locally_represented z hzdom
    have hin : (A.test i).input z ∈ (C.logarithm t.sign t.band t.band).domain rate :=
      (hloc z ⟨hz0, hzdom⟩).1
    refine ⟨(C.logarithm t.sign t.band t.band).domain rate,
      (E i).lift t.sign t.band,
      fun a => constTailTag (E i) t.sign (PacketLabel.child t.band t.prefixValues a.1), rate,
      (C.logarithm t.sign t.band t.band).domain_open _, hin, subset_univ _, rfl, ?_,
      subset_rfl, htag.trans ((E i).logarithm_lift t.sign t.band t.band), ?_⟩
    · intro _
      exact ⟨subset_univ _, rfl⟩
    · intro word
      have halg : (fun x =>
          (constTailRaw p π c ⟨t.band.castSucc, t.prefixValues⟩).value
              ((E i).lift t.sign t.band) x -
            ∑ a : {x // x ∈ constTailTerms p π t},
              Complex.exp (-(a.1 : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                (constTailRaw p π c (PacketLabel.child t.band t.prefixValues a.1)).value
                  (constTailTag (E i) t.sign (PacketLabel.child t.band t.prefixValues a.1)) x) = fun _ => (0 : ℂ) := by
        funext x
        have hparent : (constTailRaw p π c ⟨t.band.castSucc, t.prefixValues⟩).value
            ((E i).lift t.sign t.band) x =
            constTailValue p π c ⟨t.band.castSucc, t.prefixValues⟩ := rfl
        have hchild : ∀ a : {x // x ∈ constTailTerms p π t},
            (constTailRaw p π c (PacketLabel.child t.band t.prefixValues a.1)).value
              (constTailTag (E i) t.sign (PacketLabel.child t.band t.prefixValues a.1)) x =
              constTailValue p π c (PacketLabel.child t.band t.prefixValues a.1) :=
          fun _ => rfl
        rw [hparent]
        simp only [hchild]
        exact constTail_integrand_zero p π c hj
          ((C.logarithm t.sign t.band t.band).value rate x)
      have hjetEq : complexIndependentJet word (fun x =>
          (constTailRaw p π c ⟨t.band.castSucc, t.prefixValues⟩).value
              ((E i).lift t.sign t.band) x -
            ∑ a : {x // x ∈ constTailTerms p π t},
              Complex.exp (-(a.1 : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                (constTailRaw p π c (PacketLabel.child t.band t.prefixValues a.1)).value
                  (constTailTag (E i) t.sign (PacketLabel.child t.band t.prefixValues a.1)) x)
          ((A.test i).input z) =
          complexIndependentJet word (fun _ : ComplexSpace (n + k) => (0 : ℂ))
            ((A.test i).input z) :=
        congrArg (fun f => complexIndependentJet word f ((A.test i).input z)) halg
      have hzero : complexIndependentJet word (fun _ : ComplexSpace (n + k) => (0 : ℂ))
          ((A.test i).input z) = 0 := by
        rw [congrFun (complexIndependentJet_const word (0 : ℂ)) ((A.test i).input z)]
        cases word <;> simp [constTailJet]
      have hgoal : complexIndependentJet word (fun x =>
          (constTailRaw p π c ⟨t.band.castSucc, t.prefixValues⟩).value
              ((E i).lift t.sign t.band) x -
            ∑ a : {x // x ∈ constTailTerms p π t},
              Complex.exp (-(a.1 : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                (constTailRaw p π c (PacketLabel.child t.band t.prefixValues a.1)).value
                  (constTailTag (E i) t.sign (PacketLabel.child t.band t.prefixValues a.1)) x)
          ((A.test i).input z) = 0 := hjetEq.trans hzero
      dsimp only [constTailAtlas, constTailTrunc]
      exact hgoal.symm
  estimate := by
    intro _ _ _ _ _
    rw [norm_zero]
    exact mul_nonneg zero_le_one (Real.exp_nonneg _)
  }

private theorem constTail_labelGrowth {W : PacketRequest m n k b} {ι : Type}
    (C : PacketCore Tag F n b) (p : Fin m) (π : Space p.val) (c : ℂ)
    (S0 : PacketRequest m n k b) (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (L : PacketRequest m n k b)
    (back : S0.backstep ≤ W.backstep) :
    TailLabelGrowth L (tailRequested p π S0) (constTailAtlas p π c) A
      (fun i => constTailEval C p π c S0 (E i) back) (constTailK c) := by
  refine ⟨{ comparisons := constTailComparisons A.bufferBound }, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨t, ht, ht1⟩ := A.logarithm_comparisons j
    exact ⟨t, ht, ht1.symm⟩
  · intro i sign j pref word _ z hz
    have hjet : (((constTailEval C p π c S0 (E i) back).raw sign ⟨j.castSucc, pref⟩).jet word z) =
        constTailJet (constTailValue p π c ⟨j.castSucc, pref⟩) word := rfl
    rw [hjet]
    exact constTail_below_bound A i p π c { comparisons := constTailComparisons A.bufferBound }
      (α := ⟨j.castSucc, pref⟩) (word := word)
      ((A.test i).ownerRegion_onTail_subset
        (constTailEval C p π c S0 (E i) back).room sign j .band hz.1.1) hz.1.2.2 (constTailComparisons_mem A.bufferBound j)
  · intro i sign j pref word _ z hz _
    have hjet : (((constTailEval C p π c S0 (E i) back).raw sign ⟨j.castSucc, pref⟩).jet word z) =
        constTailJet (constTailValue p π c ⟨j.castSucc, pref⟩) word := rfl
    rw [hjet]
    exact constTail_domain_bound A i p π c { comparisons := constTailComparisons A.bufferBound }
      (α := ⟨j.castSucc, pref⟩) (word := word)
      ((A.test i).ownerRegion_onTail_subset
        (constTailEval C p π c S0 (E i) back).room sign j .fringe hz.1).1 hz.2.2 (constTailComparisons_mem A.bufferBound j)

private def constTailBounds {W : PacketRequest m n k b} {ι : Type}
    (C : PacketCore Tag F n b) (p : Fin m) (π : Space p.val) (c : ℂ)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (back : R.backstep ≤ W.backstep) :
    TailBoundsOn (tailRequested p π R) (constTailAtlas p π c) A E B
      (fun i => constTailEval C p π c R (E i) back) where
  constant := constTailK c
  constant_positive := constTailK_pos c
  threshold := constTailThreshold B.threshold.comparisons A.bufferBound
  threshold_expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.threshold_expressions e he
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      obtain ⟨t, ht, ht1⟩ := A.logarithm_comparisons j
      exact ⟨t, ht, ht1.symm⟩
  threshold_base := fun _ he => List.mem_append_left _ he
  cap_control := by
    intro i j l hij hjl leading free ε hε
    obtain ⟨U, hU⟩ := A.cap_control i j l hij hjl leading free ε hε
    exact ⟨U, fun q u hu hs => hU q u hu ((sub_le_sub_left back _).trans hs)⟩
  coverage := fun _ _ _ _ _ _ => mem_univ _
  growth := by
    intro i sign j pref word _ z hz
    have hjet : (((constTailEval C p π c R (E i) back).raw sign ⟨j.castSucc, pref⟩).jet word z) =
        constTailJet (constTailValue p π c ⟨j.castSucc, pref⟩) word := rfl
    rw [hjet]
    exact constTail_below_bound A i p π c
      (constTailThreshold B.threshold.comparisons A.bufferBound)
      (α := ⟨j.castSucc, pref⟩) (word := word)
      ((A.test i).ownerRegion_onTail_subset
        (constTailEval C p π c R (E i) back).room sign j .band hz.1.1) hz.1.2.2
      (constTail_log_mem _ _ j)
  side_growth := by
    intro i sign j pref word _ z hz _
    have hjet : (((constTailEval C p π c R (E i) back).raw sign ⟨j.castSucc, pref⟩).jet word z) =
        constTailJet (constTailValue p π c ⟨j.castSucc, pref⟩) word := rfl
    rw [hjet]
    exact constTail_domain_bound A i p π c
      (constTailThreshold B.threshold.comparisons A.bufferBound)
      (α := ⟨j.castSucc, pref⟩) (word := word)
      ((A.test i).ownerRegion_onTail_subset
        (constTailEval C p π c R (E i) back).room sign j .fringe hz.1).1 hz.2.2
      (constTail_log_mem _ _ j)
  safe_columns := by
    intro i u col sign j pref word _ z hz _
    have hjet : (((constTailEval C p π c R (E i) back).raw sign ⟨j.castSucc, pref⟩).jet word z) =
        constTailJet (constTailValue p π c ⟨j.castSucc, pref⟩) word := rfl
    rw [hjet]
    exact constTail_domain_bound A i p π c
      (constTailThreshold B.threshold.comparisons A.bufferBound)
      (α := ⟨j.castSucc, pref⟩) (word := word)
      ((A.test i).ownerRegion_onTail_subset
        (constTailEval C p π c R (E i) back).room sign j .band hz.1.1).1 hz.1.2.2
      (constTail_log_mem _ _ j)
  sourceCount := 0
  sourcePrecision := 1
  sourcePrecision_positive := zero_lt_one
  sources := fun i sign j α _ word _ direction =>
    { count := 0
      cutoff := Fin.elim0
      source := fun q => Fin.elim0 q
      domain := subset_univ _
      exact_sum := by
        intro _ _
        cases direction with
        | independent _ =>
          simp [constTailEval, liftedDefect, constTailJet, Finset.univ_eq_empty,
            Finset.sum_empty]
        | path =>
          simp [constTailEval, liftedDefect, constTailJet, fderiv_const_apply,
            Finset.univ_eq_empty, Finset.sum_empty]
      root_count := fun _ => rfl }
  source_count := fun _ _ _ _ _ _ _ _ => le_rfl
  source_precision := fun _ _ _ _ _ _ _ _ q => Fin.elim0 q
  source_prefactor := fun _ _ _ _ _ _ _ _ q => Fin.elim0 q
  source_cost := fun _ _ _ _ _ _ _ _ q => Fin.elim0 q
  lossFactor := 0
  lossFactor_nonnegative := le_rfl
  lossOffset := logPlusNorm c
  lossOffset_nonnegative := logPlusNorm_nonneg c
  losses := by
    intro eta cLoss _hEta _hc i _ _ z U _ _ _ sign' α _ word _ _
    have hjet : (((constTailEval C p π c R (E i) back).raw sign' α).jet word z) =
        constTailJet (constTailValue p π c α) word := rfl
    rw [hjet]
    calc logPlusNorm (constTailJet (constTailValue p π c α) word) ≤ logPlusNorm c :=
          constTail_jet_log_le p π c α word
      _ = 0 * (eta * U + cLoss) + logPlusNorm c := by
          rw [zero_mul, zero_add]
  join_losses := by
    intro eta cLoss _hEta _hc i j z _ sign l α _ _ word _ _ _
    have hjet : (((constTailEval C p π c R (E i) back).raw sign ⟨l.castSucc, α⟩).jet word z) =
        constTailJet (constTailValue p π c ⟨l.castSucc, α⟩) word := rfl
    rw [hjet]
    calc logPlusNorm (constTailJet (constTailValue p π c ⟨l.castSucc, α⟩) word) ≤ logPlusNorm c :=
          constTail_jet_log_le p π c ⟨l.castSucc, α⟩ word
      _ = 0 * (eta * (A.test i).path.joinCost j z.re + cLoss) +
            logPlusNorm c := by rw [zero_mul, zero_add]
  transitionThreshold := { comparisons := [] }
  transitionThreshold_expressions := by
    intro _ he
    simp at he
  transitionConstant := 1
  transition := fun t ht => constTailTransition C p π c R hR A E back t ht

/-- Forgetting demands of the test does not change the domains of the constant tail's
evaluation on its working interval. Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,93–127. -/
theorem constTailEval_weaken (C : PacketCore Tag F n b) (p : Fin m) (π : Space p.val) (c : ℂ)
    (S0 : PacketRequest m n k b) {W W' : PacketRequest m n k b} (h : W.Refines W')
    {T : PacketTest F n b W'} (E : PacketEvaluation C T) (back : S0.backstep ≤ W.backstep) :
    (constTailEval C p π c S0 (E.weaken h) back).domain =
      (constTailEval C p π c S0 E (back.trans h.2.2.2.2.2.2.2.2.2.2.1)).domain := rfl

/- Proof sketch. the tree has children `{π_j}` along the prefix before band `p` and `{0}` from band `p`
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
`lossOffset := logPlusNorm c`; `sideNeed := 0`, growth `max 1 (logPlusNorm c)`.
The free-node sheets (`freeSymbolAtlas_exists`, `symbolTail_free_of_atlas`) are the model. -/
/-- Constant-tail bounds retaining the input common precision on the covered interval.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127. -/
def constTailBoundsOf {W : PacketRequest m n k b} {ι : Type}
    (C : PacketCore Tag F n b) (p : Fin m) (π : Space p.val) (c : ℂ)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (back : R.backstep ≤ W.backstep) :
    TailBoundsOn (tailRequested p π R) (constTailAtlas p π c) A E B
      (fun a => constTailEval C p π c R (E a) back) :=
  { constTailBounds C p π c R hR A E B back with
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    source_precision := fun _ _ _ _ _ _ _ _ q => Fin.elim0 q
    source_cost := fun _ _ _ _ _ _ _ _ q => Fin.elim0 q }

/-- The literal constant tail with bounds retaining the input source metadata.
Source: 04-calculus.tex:101–127,245–277. -/
def constTailCoreOf (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (π : Space p.val) (c : ℂ) :
    PacketTailCore C D p π (fun _ => liftedConstant Tag (n + k) c) :=
  {
    atlas := constTailAtlas p π c
    root_eq := by
      intro _
      simpa [constTailAtlas, constTailRaw] using
        congrArg (liftedConstant Tag (n + k)) (constTail_tailRoot_value p π c)
    prefix_support := fun sign ν hν j hj =>
      constTail_prefix_support p π c sign ν hν j hj
    formula := fun sign α _ => constTail_formula C p π c sign α
    demand := fun R _ => tailRequested p π R
    demand_refines := fun R _ => (tailRequested p π R).refines_refl
    demand_guarded := fun _ _ h => h
    demand_loose := fun _ _ =>
      ⟨rfl, Set.Subset.rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl⟩
    demand_raiseSideWeight := fun _ _ _ => rfl
    demand_transitions := fun L R _ _ => TransitionOrigins.identity L.transitions R.transitions
    demand_growthExtension := fun L R hL hR h => constTail_demand_growth p π L R hL hR h
    demand_mono := fun _ _ _ _ h => tailRequested_mono p π h
    demand_itemFits := ⟨ItemDomainLists.empty, fun _ _ _ _ h => tailRequested_itemFits C p π h⟩
    demand_floor := (tailRequested_open_floor C C.labelDomains_open p π).elim fun Lst h =>
      ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    evaluate := fun R _ _ hW _ E => constTailEval C p π c R E hW.2.2.2.2.2.2.2.2.2.2.1
    evaluate_weaken := fun R _ _ _ hW _ h _ _ E => constTailEval_weaken C p π c R h E hW.2.2.2.2.2.2.2.2.2.2.1
    demand_sameShape := fun _ _ _ _ h => tailRequested_sameShape p π h
    growth_sameShape := fun _ _ _ _ => rfl
    growth := fun _ _ => constTailK c
    growth_raiseSideWeight := fun _ _ _ => rfl
    growthOfBase := fun R _ _ hW _ A E L _ _ _ _ =>
      constTail_labelGrowth C p π c R A E L hW.2.2.2.2.2.2.2.2.2.2.1
    sideNeed := fun _ _ => 0
    sideNeed_raiseSideWeight := fun _ _ _ => rfl
    bounds := fun R hR _ _ hW _ A E B _ _ _ =>
      ⟨constTailBoundsOf C p π c R hR A E B hW.2.2.2.2.2.2.2.2.2.2.1⟩
  }

/-- The constant tail retains both requested derivative orders. -/
theorem constTailCoreOf_keepsOrders (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) : (constTailCoreOf C D p π c).KeepsOrders :=
  fun _ _ => ⟨rfl, rfl⟩

/-- A constant is a tail under every prefix: its tree has the single exponent
with coordinates `π` before band `p` and zero from band `p` on.
Source: 04-calculus.tex:101–127,245–277. -/
theorem tailConst_exists (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (π : Space p.val) (c : ℂ) :
    ∃ T : PacketTailCore C D p π (fun _ => liftedConstant Tag (n + k) c), T.KeepsOrders :=
  ⟨constTailCoreOf C D p π c, constTailCoreOf_keepsOrders C D p π c⟩

end Hilbert16.OwningSymbols
