import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.ArrayLeading
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ArrayRunLeading
import Hilbert16.CleanRoom.Calculus.FormalRules
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RawAdmissible
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixLeaves
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixReads
import Hilbert16.CleanRoom.Calculus.SeriesTerminal
import Hilbert16.CleanRoom.Calculus.SeriesTransition
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The solved core of the re-expanded raw functions

The re-expanded raw function of a label reads finitely many old raw functions. On their common domain, where the
Jacobian of the equations does not vanish, it is a lifted function of the old chart; at a leaf it is an ordinary
coefficient of the formal graph array. So the re-expanded raw functions of an old scalar are functions of the old
chart given by label, with the calculated array and the root of the old scalar. A positive scalar is read at its
nonnegative labels; then its raw functions at the zero prefixes before the last depth are kept, and the children there
are nonnegative. Every zero prefix has its zero child, with its own re-expanded raw function, so the tree is pruned at
its zero prefixes.
Source: `04-calculus.tex:90–158,233–236,494–499,571–573,1018–1049,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hA : clean = true → A.tree.array.IsPositive)

/-- The ordinary coefficient of a leaf on the old chart. -/
def leafCoefficient (sign : Bool) (ν : Space m) : OrdinaryCoefficient (n + q) (Fin.append b u)
    (((formalRules symbols sign).run ν 0 m (A.tree.array sign)).coeff 0) :=
  (series_represents_withPrefixes symbols A sign clean hA).choose_spec.choose ν

def ReadSetLaw (sign : Bool) (x : PacketLabel m) (K : Finset (Source m q × Space x.1.val)) : Prop :=
    Reads (regularPoints symbols A sign x.1) K (seriesValue symbols A clean sign x.1 x.2) ∧
      (∀ ν, x = PacketLabel.leaf m ν → ∀ (ρ : Reading (sourceAtlas symbols A) sign x.1),
        ∀ w ∈ rawDomain K ρ ∩ regularPoints symbols A sign x.1 ρ,
          ordinaryPart (n + q) k w ∈ (leafCoefficient symbols A clean hA sign ν).domain →
            seriesValue symbols A clean sign x.1 x.2 ρ w = (leafCoefficient symbols A clean hA sign ν).value (ordinaryPart (n + q) k w)) ∧
      ↑K ⊆ oldLabels symbols A clean sign x.1 ∧ Reads (fun _ => univ) K (zeroJacobian symbols A sign x.1)

/-- The selected old labels at one depth have a common finite list at
every earlier prefix, including the labels of the ordinary germ.
Source: `03-separation.tex:132–147,1207–1255`, `04-calculus.tex:1010–1075`. -/
theorem exists_readSetFamily (sign : Bool) (p : Fin (m + 1)) :
    ∃ K : Space p.val → Finset (Source m q × Space p.val), FiniteReadPrefixes p K ∧
      ∀ α, ReadSetLaw symbols A clean hA sign ⟨p, α⟩ (K α) := by
  classical
  obtain ⟨L, finite, read⟩ := series_reads_withPrefixes symbols A clean sign p
  obtain ⟨J, oldJ, hJ⟩ := jacobian_reads symbols A sign p clean
  let K := fun α => L α ∪ J
  have bounded : FiniteReadPrefixes p K := by
    intro r pos γ
    obtain ⟨F, sub⟩ := finite r pos γ
    refine ⟨F ∪ J.image (fun y => cut r (ofPrefix p y.2)), fun α eq x hx => ?_⟩
    rcases Finset.mem_union.mp hx with hl | hj
    · exact Finset.mem_union_left _ (sub α eq x hl)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
  have old (α) : ↑(K α) ⊆ oldLabels symbols A clean sign p :=
    (Finset.coe_union _ _).trans_subset (union_subset (read α).1 oldJ)
  have use (α) : Reads (regularPoints symbols A sign p) (K α) (seriesValue symbols A clean sign p α) :=
    (read α).2.mono Finset.subset_union_left
  have jac (α) : Reads (fun _ => univ) (K α) (zeroJacobian symbols A sign p) :=
    hJ.mono Finset.subset_union_right
  by_cases terminal : p = Fin.last m
  · subst p
    let T := (series_represents_withPrefixes symbols A sign clean hA).choose
    have facts := (series_represents_withPrefixes symbols A sign clean hA).choose_spec.choose_spec
    refine ⟨fun α => K α ∪ T α, ?_, fun α => ⟨(use α).mono Finset.subset_union_left, ?_,
      (Finset.coe_union _ _).trans_subset (union_subset (old α) (facts.2 α).1),
      (jac α).mono Finset.subset_union_left⟩⟩
    · intro r pos γ
      obtain ⟨F, sub⟩ := bounded r pos γ
      obtain ⟨F', sub'⟩ := facts.1 r pos γ
      refine ⟨F ∪ F', fun α eq x hx => ?_⟩
      rcases Finset.mem_union.mp hx with hl | ht
      · exact Finset.mem_union_left _ (sub α eq x hl)
      · exact Finset.mem_union_right _ (sub' α eq x ht)
    · intro ν eq
      obtain rfl : α = ν := eq_of_heq (Sigma.mk.inj eq).2
      exact fun ρ w hw hd => (facts.2 α).2.value ρ w ⟨rawDomain_anti Finset.subset_union_right ρ hw.1, hw.2⟩ hd
  · exact ⟨K, bounded, fun α => ⟨use α, fun _ e => (terminal (Sigma.mk.inj e).1).elim, old α, jac α⟩⟩

/-- The finitely many old raw functions which a label reads. -/
def readSet (sign : Bool) (x : PacketLabel m) : Finset (Source m q × Space x.1.val) :=
  (exists_readSetFamily symbols A clean hA sign x.1).choose x.2

theorem readSet_spec (sign : Bool) (x : PacketLabel m) :
    ReadSetLaw symbols A clean hA sign x (readSet symbols A clean hA sign x) :=
  (exists_readSetFamily symbols A clean hA sign x.1).choose_spec.2 x.2

theorem readSet_prefixes (sign : Bool) (p : Fin (m + 1)) :
    FiniteReadPrefixes p (fun α => readSet symbols A clean hA sign ⟨p, α⟩) :=
  (exists_readSetFamily symbols A clean hA sign p).choose_spec.1

theorem exists_readSet (sign : Bool) (x : PacketLabel m) : ∃ K : Finset (Source m q × Space x.1.val),
    Reads (regularPoints symbols A sign x.1) K (seriesValue symbols A clean sign x.1 x.2) ∧
      (∀ ν, x = PacketLabel.leaf m ν → ∀ (ρ : Reading (sourceAtlas symbols A) sign x.1),
        ∀ w ∈ rawDomain K ρ ∩ regularPoints symbols A sign x.1 ρ,
          ordinaryPart (n + q) k w ∈ (leafCoefficient symbols A clean hA sign ν).domain →
            seriesValue symbols A clean sign x.1 x.2 ρ w = (leafCoefficient symbols A clean hA sign ν).value (ordinaryPart (n + q) k w)) ∧
      ↑K ⊆ oldLabels symbols A clean sign x.1 ∧ Reads (fun _ => univ) K (zeroJacobian symbols A sign x.1) :=
  ⟨_, readSet_spec symbols A clean hA sign x⟩

#print axioms readSet_prefixes

/-- A label reads only old raw functions which the re-expansion reads. -/
theorem readSet_old (sign : Bool) (x : PacketLabel m) :
    ↑(readSet symbols A clean hA sign x) ⊆ oldLabels symbols A clean sign x.1 :=
  (readSet_spec symbols A clean hA sign x).2.2.1

/-- A label reads the raw functions of the equations which the Jacobian at the zero prefix reads. -/
theorem readSet_jacobian (sign : Bool) (x : PacketLabel m) :
    Reads (fun _ => univ) (readSet symbols A clean hA sign x) (zeroJacobian symbols A sign x.1) :=
  (readSet_spec symbols A clean hA sign x).2.2.2

/-- The re-expanded raw function of a label as a lifted function of the old chart.
Source: `04-calculus.tex:95–109,1018–1049,1086–1105`. -/
def seriesLift (sign : Bool) (x : PacketLabel m) : LiftedFunction Tag ((n + q) + k) where
  Representative := {ρ : Reading (sourceAtlas symbols A) sign x.1 // ρ.Single}
  tag ρ := ρ.val.tag
  domain ρ := rawDomain (readSet symbols A clean hA sign x) ρ.val ∩ regularPoints symbols A sign x.1 ρ.val
  domain_open ρ := (readSet_spec symbols A clean hA sign x).1.isOpen ρ.val
  value ρ := seriesValue symbols A clean sign x.1 x.2 ρ.val
  smooth ρ w hw := ((readSet_spec symbols A clean hA sign x).1.smooth ρ.val w hw).contDiffWithinAt
  overlap ρ ρ' := (readSet_spec symbols A clean hA sign x).1.agree ρ.val ρ'.val

/-- The labels at which the old raw function is kept. -/
def Kept₀ (clean : Bool) (x : PacketLabel m) : Prop :=
  x = PacketLabel.root m ∨ (clean = true ∧ ∃ j : Fin m, x = ⟨j.castSucc, 0⟩)

open Classical in
/-- The raw functions of the solved slot on the old chart. -/
def labelRaw (sign : Bool) (x : PacketLabel m) : LiftedFunction Tag ((n + q) + k) :=
  if Kept₀ clean x then A.raw sign x else seriesLift symbols A clean hA sign x

theorem labelRaw_kept (sign : Bool) {x : PacketLabel m} (h : Kept₀ clean x) :
    labelRaw symbols A clean hA sign x = A.raw sign x := by
  classical
  exact ite_eq_left h

theorem labelRaw_series (sign : Bool) {x : PacketLabel m} (h : ¬Kept₀ clean x) :
    labelRaw symbols A clean hA sign x = seriesLift symbols A clean hA sign x := by
  classical
  exact ite_eq_right h

theorem nodes_pos (S : RealSquarePacketSystem P) : 0 < m := lt_of_le_of_lt (Nat.zero_le _) S.context.firstBand.isLt

theorem leaf_not_kept (S : RealSquarePacketSystem P) (clean : Bool) (ν : Space m) : ¬Kept₀ clean (PacketLabel.leaf m ν) := by
  have pos := nodes_pos S
  rintro (h | ⟨_, j, h⟩)
  · have : m = 0 := congrArg (fun x : PacketLabel m => x.1.val) h
    omega
  · have : m = j.val := congrArg (fun x : PacketLabel m => x.1.val) h
    exact absurd this j.isLt.ne'

/-! ### The calculated array -/

variable (limit : OrdinaryImplicitLimit P)

/-- The calculated array of the solved slot. -/
abbrev solvedArray : PairedArray m n b := (pureGraphArray symbols limit A.tree 0).array

theorem solvedArray_coeff (sign : Bool) (ν : FlagExponent m) : (solvedArray symbols A limit sign).coeff ν =
    limit.pullback (((formalRules symbols sign).run (exponentCoordinates m ν) 0 m (A.tree.array sign)).coeff 0) := by
  have := pureGraphArray_run symbols sign limit A.tree (exponentCoordinates m ν)
  rwa [exponentOfCoordinates_coordinates] at this

/-- The first exponent of the calculated array. Source: `04-calculus.tex:233–236,1086–1105`. -/
theorem solvedArray_leading (sign : Bool) (ν : FlagExponent m) (below : ∀ μ < ν, (A.tree.array sign).coeff μ = 0) :
    (∀ μ < ν, (solvedArray symbols A limit sign).coeff μ = 0) ∧
      (solvedArray symbols A limit sign).coeff ν = limit.pullback ((A.tree.array sign).coeff ν) := by
  have first (μ : FlagExponent m) : cut 0 μ = 0 := coordinates_ext fun l => by
    rw [cut_coordinates, ite_eq_right (Nat.not_lt_zero _), coordinates_zero]
  have key := (formalRules symbols sign).run_leading m 0 (A.tree.array sign) ν (by omega) (first ν)
    (by rw [zero_add]; exact cut_last ν) below
  refine ⟨fun μ hμ => ?_, ?_⟩
  · rw [solvedArray_coeff, key.1 μ (first μ) (by rw [zero_add]; exact cut_last μ) hμ, _root_.map_zero]
  · rw [solvedArray_coeff, key.2]

theorem solvedArray_zero (h : A.tree.array.IsZero) : (solvedArray symbols A limit).IsZero := fun sign ν => by
  have zero : A.tree.array sign = 0 := CoefficientArray.ext (funext fun ν => h sign ν)
  rw [solvedArray_coeff, zero, ArrayRules.run_zero]
  exact _root_.map_zero _

/-! ### The tree -/

/-- The children of a label: where a re-expanded raw function or the calculated array does not vanish, and the zero
child of every zero prefix, with its own re-expanded raw function (a zero packet where the expansion has none).
Source: `04-calculus.tex:494–499,571–573,1068–1105`. -/
def seriesChildren (sign : Bool) (j : Fin m) (α : Space j.val) : Set ℝ :=
  ({a | seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0} ∪
    Calculation.formalChildren (Function.support (solvedArray symbols A limit sign).coeff) j α) ∪
      {a | α = 0 ∧ a = 0}

theorem seriesChildren_finite (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (seriesChildren symbols A clean limit sign j α ∩ Iic M).Finite := by
  unfold seriesChildren
  rw [union_inter_distrib_right, union_inter_distrib_right]
  refine (Set.Finite.union ?_ (Calculation.finite_children (solvedArray symbols A limit sign).prefixLeftFinite j α M)).union
    ((Set.finite_singleton (0 : ℝ)).subset fun a ha => ha.1.2)
  refine (collisions_finite (heads_finite j (parentArray symbols A clean sign j (ofPrefix j.castSucc α)))
    (fullOwningSeeds P sign j) M).subset fun a ha => ⟨?_, ha.2⟩
  by_contra none
  refine ha.1 ?_
  rw [seriesValue_collisions symbols A clean sign j α a]
  exact Finset.sum_eq_zero fun c hc => (none ⟨c, hc⟩).elim

/-- The tree of the solved slot with the calculated array. -/
def seriesTree : PacketTree m n b where
  children := seriesChildren symbols A clean limit
  children_left_finite := seriesChildren_finite symbols A clean limit
  array := solvedArray symbols A limit
  absent_leaf sign ν j out := by
    by_contra nz
    exact out (Or.inl (Or.inr (Calculation.formal_path ν nz j)))

/-- The children at the zero prefix of a positive scalar are nonnegative. -/
theorem seriesChildren_nonneg (positive : A.tree.array.IsPositive) (sign : Bool) (j : Fin m) (a : ℝ)
    (h : a ∈ seriesChildren symbols A true limit sign j 0) : 0 ≤ a := by
  rcases h with (h | ⟨ν, hν, before, rfl⟩) | h
  · by_contra neg
    refine h ?_
    have nonneg : ∀ ν, (rawArray (sourceAtlas symbols A) sign j.succ .main (mainLabels m true)).coeff ν ≠ 0 → 0 ≤ ν :=
      fun ν nz => (rawArray_ne nz).2
    have exponent : ofPrefix j.succ (PacketLabel.child j (0 : Space j.val) a).2 = unit j a := by
      rw [child_exponent j (0 : Space j.castSucc.val) a, ofPrefix_zero, zero_add]
    unfold seriesValue seriesArray
    rw [exponent]
    refine ((rawRules symbols A sign j.succ).run_nonneg nonneg (p := j.succ.val) j.isLt).1 _ (cut_unit_lt (Nat.lt_succ_self _) a) ?_
    refine lt_of_first_difference j (fun i hi => ?_) ?_
    · rw [unit_coordinates, coordinates_zero, ite_eq_right hi.ne]
    · rw [unit_coordinates, coordinates_zero, ite_eq_left rfl]
      exact not_le.mp neg
  · have nonneg : 0 ≤ exponentOfCoordinates m ν := by
      by_contra neg
      exact hν ((solvedArray_leading symbols A limit sign 0 fun μ hμ => positive sign μ hμ).1 _ (not_le.mp neg))
    have := coordinate_nonneg (p := j) nonneg (coordinates_ext fun l => by
      rw [cut_coordinates, coordinates_zero, exponentCoordinates_ofCoordinates]
      split_ifs with hl
      · exact congrFun before ⟨l.val, hl⟩
      · rfl)
    rwa [exponentCoordinates_ofCoordinates] at this
  · exact h.2.ge

theorem solvedArray_positive (positive : A.tree.array.IsPositive) : (solvedArray symbols A limit).IsPositive := fun sign μ hμ =>
  (solvedArray_leading symbols A limit sign 0 fun μ hμ => positive sign μ hμ).1 μ hμ

/-! ### Functions of the old chart given by label -/

variable {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} (G : LiftedImplicitGraph S R B)

/-- The re-expanded raw functions of an old atlas as functions of the old chart given by label, with the calculated
array. Source: `04-calculus.tex:1018–1105`. -/
def seriesLabels : LabelFunctions G A where
  raw := labelRaw symbols A clean hA
  raw_independent sign x := by
    by_cases h : Kept₀ clean x
    · rw [labelRaw_kept symbols A clean hA sign h]
      exact A.raw_independent sign x
    · rw [labelRaw_series symbols A clean hA sign h]
      exact fun ρ x y hx hy h1 h2 => (readSet_spec symbols A clean hA sign _).1.independent ρ.val ρ.property x y hx hy h1 h2
  root sign := labelRaw_kept symbols A clean hA sign (Or.inl rfl)
  tree := seriesTree symbols A clean G.ordinary
  coefficient sign ν := by
    have e := pureGraphArray_run symbols sign G.ordinary A.tree ν
    exact e ▸ pulledCoefficient G.ordinary (leafCoefficient symbols A clean hA sign ν)
  terminal_identity sign ν := by
    have e := pureGraphArray_run symbols sign G.ordinary A.tree ν
    have cast {c c' : ComplexOrdinaryGerm b} (h : c = c') (C : OrdinaryCoefficient n b c') :
        (h ▸ C : OrdinaryCoefficient n b c).domain = C.domain ∧ (h ▸ C : OrdinaryCoefficient n b c).value = C.value := by
      subst h
      exact ⟨rfl, rfl⟩
    rw [labelRaw_series symbols A clean hA sign (leaf_not_kept S clean ν)]
    intro ρ w t hw part ht
    obtain ⟨hd, hv⟩ := cast e (pulledCoefficient G.ordinary (leafCoefficient symbols A clean hA sign ν))
    have ht' : t ∈ (pulledCoefficient G.ordinary (leafCoefficient symbols A clean hA sign ν)).domain := by
      rw [← hd]
      exact ht
    refine Eq.trans ?_ (congrFun hv t).symm
    have inside : ordinaryPart (n + q) k w ∈ (leafCoefficient symbols A clean hA sign ν).domain := by
      change (fun i => w (Fin.castAdd k i)) ∈ _
      rw [part]
      exact ht'.2
    refine ((readSet_spec symbols A clean hA sign (PacketLabel.leaf m ν)).2.1 ν rfl ρ.val w hw inside).trans ?_
    change (leafCoefficient symbols A clean hA sign ν).value (fun i => w (Fin.castAdd k i)) = _
    rw [part]
    rfl
  absent_raw sign j α a out := by
    have h : ¬Kept₀ clean (PacketLabel.child j α a) := by
      rintro (h | ⟨-, i, h⟩)
      · exact absurd (congrArg (fun x : PacketLabel m => x.1.val) h) (Nat.succ_ne_zero j.val)
      · have depth : j.val + 1 = i.val := congrArg (fun x : PacketLabel m => x.1.val) h
        have coordinate (l : ℕ) (hl : l < j.val + 1) : (PacketLabel.child j α a).2 ⟨l, hl⟩ = 0 := by
          have key : ∀ (x y : PacketLabel m) (e : x = y) (l : ℕ) (h1 : l < x.1.val) (h2 : l < y.1.val), x.2 ⟨l, h1⟩ = y.2 ⟨l, h2⟩ := by
            rintro x _ rfl l _ _
            rfl
          exact key _ _ h l hl (by change l < i.val; omega)
        refine out (Or.inr ⟨funext fun l => ?_, ?_⟩)
        · have := coordinate l.val (Nat.lt_succ_of_lt l.isLt)
          exact (Fin.snoc_castSucc (α := fun _ => ℝ) a α l).symm.trans this
        · have := coordinate j.val (Nat.lt_succ_self _)
          exact (Fin.snoc_last (α := fun _ => ℝ) a α).symm.trans this
    rw [labelRaw_series symbols A clean hA sign h]
    intro ρ x _
    have zero : seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 = 0 := by
      by_contra nz
      exact out (Or.inl (Or.inl nz))
    exact congrFun (congrFun zero ρ.val) x

theorem seriesLabels_array :
    (seriesLabels symbols A clean hA G).tree.array = (pureGraphArray symbols G.ordinary A.tree 0).array := rfl

/-- The raw functions of a positive scalar at the zero prefixes before the last depth are kept. -/
theorem seriesLabels_zero (positive : A.tree.array.IsPositive) (sign : Bool) (j : Fin m) :
    (seriesLabels symbols A true (fun _ => positive) G).raw sign ⟨j.castSucc, 0⟩ = A.raw sign ⟨j.castSucc, 0⟩ :=
  labelRaw_kept symbols A true _ sign (Or.inr ⟨rfl, j, rfl⟩)

#print axioms seriesLabels
#print axioms solvedArray_leading
#print axioms seriesChildren_nonneg

end Hilbert16.CleanRoom.Series
