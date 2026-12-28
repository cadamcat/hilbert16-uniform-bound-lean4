import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TerminalOpenDomain
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.SourceRetention
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.SourceLossCut
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.TailWindow
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The background exponential on the last band

Source: 03-separation.tex:62–76; 04-calculus.tex:141–158,315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ### Section 1: Coordinates, last-band leaves, and prefix-left-finiteness -/

private def ordinaryProjection (x : ComplexSpace (n + k)) : ComplexSpace n :=
  fun j => x (Fin.castAdd k j)

private theorem continuous_ordinaryProjection :
    Continuous (ordinaryProjection (n := n) (k := k)) :=
  continuous_pi fun j => continuous_apply (Fin.castAdd k j)

private theorem contDiff_ordinaryProjection :
    ContDiff ℝ (⊤ : ℕ∞) (ordinaryProjection (n := n) (k := k)) :=
  contDiff_pi.mpr fun j => contDiff_apply ℝ ℂ (Fin.castAdd k j)

private def lastLeaf (p : Fin m) (a : ℝ) : Space m :=
  fun j => if j = p then a else 0

@[simp]
private theorem lastLeaf_self (p : Fin m) (a : ℝ) : lastLeaf p a p = a :=
  ite_eq_left rfl

private theorem lastLeaf_ne (p : Fin m) (a : ℝ) {j : Fin m} (hj : j ≠ p) :
    lastLeaf p a j = 0 :=
  ite_eq_right hj

private theorem child_zero_eq_leaf (p : Fin m) (hlast : p.val + 1 = m) (a : ℝ) :
    PacketLabel.child p (0 : Space p.val) a = PacketLabel.leaf m (lastLeaf p a) := by
  rcases p with ⟨pv, hpv⟩
  dsimp only [PacketLabel.child, PacketLabel.leaf] at hlast ⊢
  subst hlast
  congr 1
  funext j
  by_cases hj : j.val = pv
  · have hj' : j = Fin.last pv := Fin.ext hj
    subst hj'
    simp [Fin.snoc, lastLeaf, Fin.last]
  · have hjlt : j.val < pv := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
    have hsnoc : Fin.snoc (α := fun _ => ℝ) (0 : Space pv) a j = 0 := by
      simp [Fin.snoc, hjlt]
    have hleaf : lastLeaf ⟨pv, hpv⟩ a j = 0 :=
      lastLeaf_ne ⟨pv, hpv⟩ a (fun h => hj (congrArg Fin.val h))
    exact hsnoc.trans hleaf.symm

private theorem prefixLeftFinite_of_coord_sets :
    ∀ {d : ℕ} (S : Fin d → Set ℝ),
      (∀ j : Fin d, ∀ M : ℝ, (S j ∩ Set.Iic M).Finite) →
      ∀ {A : Set (Retest.FlagExponent d)},
        (∀ x ∈ A, ∀ j : Fin d, exponentCoordinates d x j ∈ S j) →
        Retest.PrefixLeftFinite A
  | 0, _, _, _, _ => trivial
  | d + 1, S, hS, A, hA => by
    refine ⟨fun M => (hS 0 M).subset ?_, fun a =>
      prefixLeftFinite_of_coord_sets (fun j => S j.succ) (fun j M => hS j.succ M) ?_⟩
    · rintro b₀ ⟨⟨x, hxA, rfl⟩, hbM⟩
      exact ⟨hA x hxA 0, hbM⟩
    · intro y hy j
      exact hA (toLex (a, y)) hy j.succ

private theorem isOpen_forall_mem_list {α β : Type*} [TopologicalSpace α] :
    ∀ (L : List β) (P : ∀ b ∈ L, Set α), (∀ b hb, IsOpen (P b hb)) →
      IsOpen {x : α | ∀ b (hb : b ∈ L), x ∈ P b hb}
  | [], _, _ => by
    convert isOpen_univ
    ext x
    simp
  | a :: rest, P, hP => by
    have hhead : IsOpen (P a List.mem_cons_self) := hP a List.mem_cons_self
    have htail : IsOpen {x : α | ∀ b (hb : b ∈ rest),
        x ∈ P b (List.mem_cons_of_mem a hb)} :=
      isOpen_forall_mem_list rest (fun b hb => P b (List.mem_cons_of_mem a hb))
        (fun b hb => hP b (List.mem_cons_of_mem a hb))
    convert hhead.inter htail using 1
    ext x
    exact ⟨fun h => ⟨h a List.mem_cons_self, fun b hb => h b (List.mem_cons_of_mem a hb)⟩,
      fun ⟨ha, hrest⟩ b hb => by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ha
        · exact hrest b hb'⟩

/-! ### Section 2: Ordinary leaf coefficients and their formulas -/

private def ordinaryCoefficientZero (n : ℕ) (b : Space n) :
    OrdinaryCoefficient n b 0 where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => 0
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

private def ordinaryCoefficientConst (n : ℕ) (b : Space n) (c : ℂ) :
    OrdinaryCoefficient n b (ComplexOrdinaryGerm.ofFun (fun _ => c) analyticAt_const) where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => c
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

private def expGerm (c : ComplexOrdinaryGerm b) : ComplexOrdinaryGerm b :=
  ComplexOrdinaryGerm.ofFun (fun t : Space n => Complex.exp (ComplexOrdinaryGerm.representative c t))
    ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp (ComplexOrdinaryGerm.analytic_representative c))

private def ordinaryCoefficientExp {c : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) : OrdinaryCoefficient n b (expGerm c) where
  domain := A.domain
  domain_open := A.domain_open
  contains_germ := A.contains_germ
  value := fun x => Complex.exp (A.value x)
  analytic := fun x hx => analyticAt_cexp.comp (A.analytic x hx)
  coefficient_germ := by
    apply Germ.coe_eq.mpr
    have heq : (fun t : Space n => A.value (fun j => (t j : ℂ))) =ᶠ[𝓝 b]
        ComplexOrdinaryGerm.representative c :=
      Germ.coe_eq.mp (A.coefficient_germ.trans (ComplexOrdinaryGerm.germ_representative c).symm)
    exact heq.mono fun t ht => congrArg Complex.exp ht

private structure LeafFnRep (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool)
    (atoms : List ℝ) where
  lift : Tag
  rep : ∀ b₀ ∈ atoms,
    ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m (lastLeaf p b₀))).Representative
  same_tag : ∀ b₀ (hb₀ : b₀ ∈ atoms),
    ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m (lastLeaf p b₀))).tag (rep b₀ hb₀) = lift

private def leafRepDomain (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool)
    (ordDom : Set (ComplexSpace n)) (atoms : List ℝ)
    (r : LeafFnRep C p l sign atoms) : Set (ComplexSpace (n + k)) :=
  (ordinaryProjection ⁻¹' ordDom) ∩
    {x | ∀ b₀ (hb₀ : b₀ ∈ atoms),
      x ∈ ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m (lastLeaf p b₀))).domain
        (r.rep b₀ hb₀) ∧
      ordinaryProjection x ∈
        ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain}

private def mkLeafFn (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool)
    {germ : ComplexOrdinaryGerm b} (ord : OrdinaryCoefficient n b germ) (atoms : List ℝ) :
    LiftedFunction Tag (n + k) where
  Representative := LeafFnRep C p l sign atoms
  tag := fun r => r.lift
  domain := leafRepDomain C p l sign ord.domain atoms
  domain_open := fun r =>
    (ord.domain_open.preimage continuous_ordinaryProjection).inter
      (isOpen_forall_mem_list atoms _ fun b₀ hb₀ =>
        (((C.backgroundAtlas l).raw sign (PacketLabel.leaf m (lastLeaf p b₀))).domain_open
          (r.rep b₀ hb₀)).inter
          (((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain_open.preimage
            continuous_ordinaryProjection))
  value := fun _ x => ord.value (ordinaryProjection x)
  smooth := fun _ =>
    (((ord.analytic.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).comp
      contDiff_ordinaryProjection.contDiffOn (fun _ hx => hx)).mono Set.inter_subset_left
  overlap := fun _ _ _ _ _ => rfl

private theorem mkLeafFn_independentBefore (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m)
    (sign : Bool) {germ : ComplexOrdinaryGerm b} (ord : OrdinaryCoefficient n b germ)
    (atoms : List ℝ) (node : Fin k → ℕ) (depth : ℕ) :
    (mkLeafFn C p l sign ord atoms).IndependentBefore node depth :=
  fun _ _ _ _ _ hord _ => congrArg ord.value (funext hord)

private def leafAtomValuation (C : PacketCore Tag F n b) :
    PacketAtom C → ComplexSpace (n + k) → ℂ
  | .backgroundRaw l' s' ⟨d, ν⟩ => fun y =>
      if h : d.val = m then
        ((C.backgroundAtlas l').coefficient s' (fun j => ν ⟨j.val, by omega⟩)).value
          (ordinaryProjection y)
      else 0
  | _ => fun _ => 0

@[simp]
private theorem leafAtomValuation_backgroundLeaf (C : PacketCore Tag F n b)
    (l' : Fin m) (s' : Bool) (ν : Space m) (y : ComplexSpace (n + k)) :
    leafAtomValuation C (.backgroundRaw l' s' (PacketLabel.leaf m ν)) y =
      ((C.backgroundAtlas l').coefficient s' ν).value (ordinaryProjection y) := by
  simp [leafAtomValuation, PacketLabel.leaf]

private structure LeafCoef (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool) where
  germ : ComplexOrdinaryGerm b
  ord : OrdinaryCoefficient n b germ
  atoms : List ℝ
  atoms_domain : ∀ x : ComplexSpace n,
    (∀ b₀ ∈ atoms, x ∈ ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain) →
      x ∈ ord.domain
  formula : PacketFormula C
  formula_atoms : ∀ a ∈ formula.atoms,
    ∃ b₀ ∈ atoms, a = PacketAtom.backgroundRaw l sign (PacketLabel.leaf m (lastLeaf p b₀))
  formula_regular : ∀ v y, formula.RegularAt v y
  formula_eval : ∀ y, ordinaryProjection y ∈ ord.domain →
    formula.eval (leafAtomValuation C) y = ord.value (ordinaryProjection y)

namespace LeafCoef

variable {C : PacketCore Tag F n b} {p : Fin m} {l : Fin m} {sign : Bool}

private def fn (X : LeafCoef C p l sign) : LiftedFunction Tag (n + k) :=
  mkLeafFn C p l sign X.ord X.atoms

private theorem localFormula (X : LeafCoef C p l sign) :
    LocalPacketFormula C X.fn X.formula where
  local_formula := by
    intro r x hx
    refine ⟨X.fn.domain r, leafAtomValuation C, X.fn.domain_open r, hx, Subset.rfl, ?_,
      fun y _ => X.formula_regular _ y, fun y hy => (X.formula_eval y hy.1).symm⟩
    intro a ha
    obtain ⟨b₀, hb₀, rfl⟩ := X.formula_atoms a ha
    refine ⟨r.rep b₀ hb₀, r.same_tag b₀ hb₀, fun y hy => (hy.2 b₀ hb₀).1, fun y hy => ?_⟩
    rw [leafAtomValuation_backgroundLeaf]
    exact ((C.backgroundAtlas l).terminal_identity sign (lastLeaf p b₀) (r.rep b₀ hb₀) y
      (hy.2 b₀ hb₀).1 (hy.2 b₀ hb₀).2).symm

private def zero (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool) :
    LeafCoef C p l sign where
  germ := 0
  ord := ordinaryCoefficientZero n b
  atoms := []
  atoms_domain := fun _ _ => Set.mem_univ _
  formula := .constant 0
  formula_atoms := by intro a ha; simp [PacketFormula.atoms] at ha
  formula_regular := fun _ _ => trivial
  formula_eval := fun _ _ => rfl

private def const (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool) (c : ℂ) :
    LeafCoef C p l sign where
  germ := ComplexOrdinaryGerm.ofFun (fun _ => c) analyticAt_const
  ord := ordinaryCoefficientConst n b c
  atoms := []
  atoms_domain := fun _ _ => Set.mem_univ _
  formula := .constant c
  formula_atoms := by intro a ha; simp [PacketFormula.atoms] at ha
  formula_regular := fun _ _ => trivial
  formula_eval := fun _ _ => rfl

private def background (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool)
    (b₀ : ℝ) : LeafCoef C p l sign where
  germ := (((C.backgroundAtlas l).tree.array sign).coeff
    (exponentOfCoordinates m (lastLeaf p b₀)))
  ord := (C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)
  atoms := [b₀]
  atoms_domain := fun x hx => hx b₀ (List.mem_singleton_self b₀)
  formula := .atom (.backgroundRaw l sign (PacketLabel.leaf m (lastLeaf p b₀)))
  formula_atoms := by
    intro a ha
    simp only [PacketFormula.atoms, List.mem_singleton] at ha
    exact ⟨b₀, List.mem_singleton_self b₀, ha⟩
  formula_regular := fun _ _ => trivial
  formula_eval := fun y _ => leafAtomValuation_backgroundLeaf C l sign (lastLeaf p b₀) y

private def add (X Y : LeafCoef C p l sign) : LeafCoef C p l sign where
  germ := X.germ + Y.germ
  ord := ordinaryCoefficientAdd X.ord Y.ord
  atoms := X.atoms ++ Y.atoms
  atoms_domain := fun x hx =>
    ⟨X.atoms_domain x (fun b₀ hb₀ => hx b₀ (List.mem_append_left _ hb₀)),
      Y.atoms_domain x (fun b₀ hb₀ => hx b₀ (List.mem_append_right _ hb₀))⟩
  formula := .add X.formula Y.formula
  formula_atoms := by
    intro a ha
    simp only [PacketFormula.atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨b₀, hb₀, h⟩ := X.formula_atoms a ha
      exact ⟨b₀, List.mem_append_left _ hb₀, h⟩
    · obtain ⟨b₀, hb₀, h⟩ := Y.formula_atoms a ha
      exact ⟨b₀, List.mem_append_right _ hb₀, h⟩
  formula_regular := fun v y => ⟨X.formula_regular v y, Y.formula_regular v y⟩
  formula_eval := fun y hy => by
    show X.formula.eval (leafAtomValuation C) y + Y.formula.eval (leafAtomValuation C) y =
      X.ord.value (ordinaryProjection y) + Y.ord.value (ordinaryProjection y)
    rw [X.formula_eval y hy.1, Y.formula_eval y hy.2]

private def mul (X Y : LeafCoef C p l sign) : LeafCoef C p l sign where
  germ := X.germ * Y.germ
  ord := ordinaryCoefficientMul X.ord Y.ord
  atoms := X.atoms ++ Y.atoms
  atoms_domain := fun x hx =>
    ⟨X.atoms_domain x (fun b₀ hb₀ => hx b₀ (List.mem_append_left _ hb₀)),
      Y.atoms_domain x (fun b₀ hb₀ => hx b₀ (List.mem_append_right _ hb₀))⟩
  formula := .mul X.formula Y.formula
  formula_atoms := by
    intro a ha
    simp only [PacketFormula.atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨b₀, hb₀, h⟩ := X.formula_atoms a ha
      exact ⟨b₀, List.mem_append_left _ hb₀, h⟩
    · obtain ⟨b₀, hb₀, h⟩ := Y.formula_atoms a ha
      exact ⟨b₀, List.mem_append_right _ hb₀, h⟩
  formula_regular := fun v y => ⟨X.formula_regular v y, Y.formula_regular v y⟩
  formula_eval := fun y hy => by
    show X.formula.eval (leafAtomValuation C) y * Y.formula.eval (leafAtomValuation C) y =
      X.ord.value (ordinaryProjection y) * Y.ord.value (ordinaryProjection y)
    rw [X.formula_eval y hy.1, Y.formula_eval y hy.2]

private def exp (X : LeafCoef C p l sign) : LeafCoef C p l sign where
  germ := expGerm X.germ
  ord := ordinaryCoefficientExp X.ord
  atoms := X.atoms
  atoms_domain := X.atoms_domain
  formula := .exp X.formula
  formula_atoms := X.formula_atoms
  formula_regular := fun v y => X.formula_regular v y
  formula_eval := fun y hy => by
    show Complex.exp (X.formula.eval (leafAtomValuation C) y) =
      Complex.exp (X.ord.value (ordinaryProjection y))
    rw [X.formula_eval y hy]

private def listSum (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool) :
    List (LeafCoef C p l sign) → LeafCoef C p l sign
  | [] => zero C p l sign
  | X :: Xs => add X (listSum C p l sign Xs)

private theorem listSum_ord_domain :
    ∀ (Xs : List (LeafCoef C p l sign)) (x : ComplexSpace n),
      (∀ X ∈ Xs, x ∈ X.ord.domain) → x ∈ (listSum C p l sign Xs).ord.domain
  | [], _, _ => Set.mem_univ _
  | X :: Xs, x, h =>
    ⟨h X List.mem_cons_self,
      listSum_ord_domain Xs x (fun Y hY => h Y (List.mem_cons_of_mem _ hY))⟩

private theorem listSum_ord_value :
    ∀ (Xs : List (LeafCoef C p l sign)) (x : ComplexSpace n),
      (listSum C p l sign Xs).ord.value x = (Xs.map (fun X => X.ord.value x)).sum
  | [], _ => rfl
  | X :: Xs, x => by
    simp only [listSum, List.map_cons, List.sum_cons]
    exact congrArg (X.ord.value x + ·) (listSum_ord_value Xs x)

private theorem listSum_atoms :
    ∀ (Xs : List (LeafCoef C p l sign)) {b₀ : ℝ},
      b₀ ∈ (listSum C p l sign Xs).atoms → ∃ X ∈ Xs, b₀ ∈ X.atoms
  | [], _, h => by simp [listSum, zero] at h
  | X :: Xs, b₀, h => by
    simp only [listSum, add, List.mem_append] at h
    rcases h with h | h
    · exact ⟨X, List.mem_cons_self, h⟩
    · obtain ⟨Y, hY, hbY⟩ := listSum_atoms Xs h
      exact ⟨Y, List.mem_cons_of_mem _ hY, hbY⟩

private theorem listSum_ord_value_zero :
    ∀ (Xs : List (LeafCoef C p l sign)),
      (∀ X ∈ Xs, X.ord.value = fun _ => 0) →
      (listSum C p l sign Xs).ord.value = fun _ => 0
  | [], _ => rfl
  | X :: Xs, h => by
    funext x
    have hX : X.ord.value x = 0 := congrFun (h X List.mem_cons_self) x
    have hXs : (listSum C p l sign Xs).ord.value x = 0 :=
      congrFun (listSum_ord_value_zero Xs (fun Y hY => h Y (List.mem_cons_of_mem _ hY))) x
    show X.ord.value x + (listSum C p l sign Xs).ord.value x = 0
    rw [hX, hXs, add_zero]

private theorem listSum_germ_zero :
    ∀ (Xs : List (LeafCoef C p l sign)),
      (∀ X ∈ Xs, X.germ = 0) →
      (listSum C p l sign Xs).germ = 0
  | [], _ => rfl
  | X :: Xs, h => by
    show X.germ + (listSum C p l sign Xs).germ = 0
    rw [h X List.mem_cons_self,
      listSum_germ_zero Xs (fun Y hY => h Y (List.mem_cons_of_mem _ hY)), add_zero]

end LeafCoef

/-! ### Section 3: Leaf series on the last band -/

private structure LeafSeries (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool) where
  support : Set ℝ
  left_finite : ∀ M : ℝ, (support ∩ Set.Iic M).Finite
  nonneg : ∀ a ∈ support, 0 ≤ a
  coef : ℝ → LeafCoef C p l sign
  absent_ord : ∀ a ∉ support, (coef a).ord.value = fun _ => 0
  absent_germ : ∀ a ∉ support, (coef a).germ = 0

namespace LeafSeries

variable {C : PacketCore Tag F n b} {p : Fin m} {l : Fin m} {sign : Bool}

open Classical in
private def terms (S : LeafSeries C p l sign) (c : ℝ) : Finset ℝ :=
  (S.left_finite c).toFinset.filter (· < c)

private theorem mem_terms (S : LeafSeries C p l sign) (c a : ℝ) :
    a ∈ S.terms c ↔ a ∈ S.support ∧ a < c := by
  classical
  simp only [terms, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iic]
  exact ⟨fun ⟨⟨h, _⟩, hc⟩ => ⟨h, hc⟩, fun ⟨h, hc⟩ => ⟨⟨h, hc.le⟩, hc⟩⟩

private def Positive (S : LeafSeries C p l sign) : Prop :=
  ∀ a ∈ S.support, 0 < a

private theorem exists_lower (S : LeafSeries C p l sign) (hS : S.Positive) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S.support, δ ≤ a := by
  by_cases hne : S.support.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have hfin := S.left_finite a₀
    have hT : hfin.toFinset.Nonempty := ⟨a₀, hfin.mem_toFinset.mpr ⟨ha₀, Set.mem_Iic.mpr le_rfl⟩⟩
    refine ⟨hfin.toFinset.min' hT, ?_, ?_⟩
    · exact hS _ (hfin.mem_toFinset.mp (Finset.min'_mem _ hT)).1
    · intro a ha
      by_cases hle : a ≤ a₀
      · exact Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨ha, hle⟩)
      · exact (Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨ha₀, Set.mem_Iic.mpr le_rfl⟩)).trans
          (le_of_lt (not_le.mp hle))
  · exact ⟨1, one_pos, fun a ha => absurd ⟨a, ha⟩ hne⟩

open Classical in
private def constant (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool) (z : ℂ) :
    LeafSeries C p l sign where
  support := {0}
  left_finite := fun _ => (Set.finite_singleton 0).subset Set.inter_subset_left
  nonneg := fun a ha => by rw [Set.mem_singleton_iff.mp ha]
  coef := fun a => if a = 0 then LeafCoef.const C p l sign z else LeafCoef.zero C p l sign
  absent_ord := fun a ha => by
    rw [ite_eq_right (Set.mem_singleton_iff.not.mp ha)]
    rfl
  absent_germ := fun a ha => by
    rw [ite_eq_right (Set.mem_singleton_iff.not.mp ha)]
    rfl

open Classical in
private def scale (z : ℂ) (S : LeafSeries C p l sign) : LeafSeries C p l sign where
  support := S.support
  left_finite := S.left_finite
  nonneg := S.nonneg
  coef := fun a =>
    if a ∈ S.support then (LeafCoef.const C p l sign z).mul (S.coef a)
    else LeafCoef.zero C p l sign
  absent_ord := fun a ha => by rw [ite_eq_right ha]; rfl
  absent_germ := fun a ha => by rw [ite_eq_right ha]; rfl

open Classical in
private def mulCoef (X : LeafCoef C p l sign) (S : LeafSeries C p l sign) :
    LeafSeries C p l sign where
  support := S.support
  left_finite := S.left_finite
  nonneg := S.nonneg
  coef := fun a =>
    if a ∈ S.support then X.mul (S.coef a)
    else LeafCoef.zero C p l sign
  absent_ord := fun a ha => by rw [ite_eq_right ha]; rfl
  absent_germ := fun a ha => by rw [ite_eq_right ha]; rfl

open Classical in
private def posPart (S : LeafSeries C p l sign) : LeafSeries C p l sign where
  support := S.support \ {0}
  left_finite := fun M => (S.left_finite M).subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  nonneg := fun a ha => S.nonneg a ha.1
  coef := fun a => if a = 0 then LeafCoef.zero C p l sign else S.coef a
  absent_ord := fun a ha => by
    by_cases h0 : a = 0
    · rw [ite_eq_left h0]; rfl
    · rw [ite_eq_right h0]; exact S.absent_ord a (fun h => ha ⟨h, h0⟩)
  absent_germ := fun a ha => by
    by_cases h0 : a = 0
    · rw [ite_eq_left h0]; rfl
    · rw [ite_eq_right h0]; exact S.absent_germ a (fun h => ha ⟨h, h0⟩)

private theorem posPart_positive (S : LeafSeries C p l sign) : S.posPart.Positive :=
  fun a ha => lt_of_le_of_ne (S.nonneg a ha.1) (Ne.symm ha.2)

private def pairs (S₁ S₂ : LeafSeries C p l sign) (a : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ S₁.support ∧ q.2 ∈ S₂.support ∧ q.1 + q.2 = a}

private theorem pairs_finite (S₁ S₂ : LeafSeries C p l sign) (a : ℝ) :
    (pairs S₁ S₂ a).Finite := by
  refine ((S₁.left_finite a).prod (S₂.left_finite a)).subset ?_
  rintro ⟨a₁, a₂⟩ ⟨h₁, h₂, hs⟩
  have := S₁.nonneg a₁ h₁
  have := S₂.nonneg a₂ h₂
  exact ⟨⟨h₁, show a₁ ≤ a by linarith⟩, ⟨h₂, show a₂ ≤ a by linarith⟩⟩

private def mul (S₁ S₂ : LeafSeries C p l sign) : LeafSeries C p l sign where
  support := Set.image2 (· + ·) S₁.support S₂.support
  left_finite := fun M => by
    refine ((S₁.left_finite M).image2 (· + ·) (S₂.left_finite M)).subset ?_
    rintro _ ⟨⟨a₁, h₁, a₂, h₂, rfl⟩, hM⟩
    have := S₁.nonneg a₁ h₁
    have := S₂.nonneg a₂ h₂
    have hM' : a₁ + a₂ ≤ M := hM
    exact ⟨a₁, ⟨h₁, show a₁ ≤ M by linarith⟩, a₂, ⟨h₂, show a₂ ≤ M by linarith⟩, rfl⟩
  nonneg := by
    rintro _ ⟨a₁, h₁, a₂, h₂, rfl⟩
    exact add_nonneg (S₁.nonneg a₁ h₁) (S₂.nonneg a₂ h₂)
  coef := fun a => LeafCoef.listSum C p l sign
    ((pairs_finite S₁ S₂ a).toFinset.toList.map fun q => (S₁.coef q.1).mul (S₂.coef q.2))
  absent_ord := by
    intro a ha
    apply LeafCoef.listSum_ord_value_zero
    intro X hX
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hX
    have hqp : q ∈ pairs S₁ S₂ a := (pairs_finite S₁ S₂ a).mem_toFinset.mp (Finset.mem_toList.mp hq)
    exact absurd ⟨q.1, hqp.1, q.2, hqp.2.1, hqp.2.2⟩ ha
  absent_germ := by
    intro a ha
    apply LeafCoef.listSum_germ_zero
    intro X hX
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hX
    have hqp : q ∈ pairs S₁ S₂ a := (pairs_finite S₁ S₂ a).mem_toFinset.mp (Finset.mem_toList.mp hq)
    exact absurd ⟨q.1, hqp.1, q.2, hqp.2.1, hqp.2.2⟩ ha

private def pow (S : LeafSeries C p l sign) : ℕ → LeafSeries C p l sign
  | 0 => constant C p l sign 1
  | d + 1 => mul (pow S d) S

private theorem pow_support_lower (S : LeafSeries C p l sign) {δ : ℝ}
    (hδ : ∀ a ∈ S.support, δ ≤ a) : ∀ (d : ℕ), ∀ a ∈ (pow S d).support, (d : ℝ) * δ ≤ a
  | 0, a, ha => by
    have : a = 0 := ha
    simp [this]
  | d + 1, _, ⟨a₁, h₁, a₂, h₂, rfl⟩ => by
    have := pow_support_lower S hδ d a₁ h₁
    have := hδ a₂ h₂
    push_cast
    linarith

private def locSum (s : ℕ → LeafSeries C p l sign) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ d, ∀ a ∈ (s d).support, (d : ℝ) * δ ≤ a) : LeafSeries C p l sign where
  support := ⋃ d, (s d).support
  left_finite := fun M => by
    refine (Set.Finite.biUnion (Finset.range (⌊M / δ⌋₊ + 1)).finite_toSet
      (fun d _ => (s d).left_finite M)).subset ?_
    rintro a ⟨ha, hM⟩
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp ha
    refine Set.mem_biUnion (x := d) ?_ ⟨hd, hM⟩
    have h1 := hs d a hd
    have hM' : a ≤ M := hM
    have h2 : (d : ℝ) ≤ M / δ := by rw [le_div_iff₀ hδ]; linarith
    have h3 : d ≤ ⌊M / δ⌋₊ := Nat.le_floor h2
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  nonneg := fun a ha => by
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp ha
    exact (s d).nonneg a hd
  coef := fun a => LeafCoef.listSum C p l sign
    ((List.range (⌊a / δ⌋₊ + 1)).map fun d => (s d).coef a)
  absent_ord := by
    intro a ha
    apply LeafCoef.listSum_ord_value_zero
    intro X hX
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hX
    exact (s d).absent_ord a (fun h => ha (Set.mem_iUnion.mpr ⟨d, h⟩))
  absent_germ := by
    intro a ha
    apply LeafCoef.listSum_germ_zero
    intro X hX
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hX
    exact (s d).absent_germ a (fun h => ha (Set.mem_iUnion.mpr ⟨d, h⟩))

private def exp (S : LeafSeries C p l sign) (hS : S.Positive) : LeafSeries C p l sign :=
  locSum (fun d => scale ((d.factorial : ℂ)⁻¹) (pow S d))
    (S.exists_lower hS).choose (S.exists_lower hS).choose_spec.1
    (pow_support_lower S (S.exists_lower hS).choose_spec.2)

end LeafSeries

open Classical in
private def lastBackgroundSeries (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m)
    (sign : Bool) : LeafSeries C p l sign where
  support := (C.backgroundAtlas l).tree.children sign p 0
  left_finite := (C.backgroundAtlas l).tree.children_left_finite sign p 0
  nonneg := C.background_nonnegative_children l sign p
  coef := fun a =>
    if a ∈ (C.backgroundAtlas l).tree.children sign p 0 then
      LeafCoef.background C p l sign a
    else LeafCoef.zero C p l sign
  absent_ord := fun a ha => by rw [ite_eq_right ha]; rfl
  absent_germ := fun a ha => by rw [ite_eq_right ha]; rfl

private def lastExpSeries (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool) :
    LeafSeries C p l sign :=
  LeafSeries.mulCoef (((lastBackgroundSeries C p l sign).coef 0).exp)
    (LeafSeries.exp (lastBackgroundSeries C p l sign).posPart
      (LeafSeries.posPart_positive _))

/-! ### Section 4: The tail atlas on the last band -/

open Classical in
private def lastExpArray (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m) (sign : Bool) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm b) where
  coeff := fun ν =>
    if ∀ j : Fin m, j ≠ p → exponentCoordinates m ν j = 0 then
      ((lastExpSeries C p l sign).coef (exponentCoordinates m ν p)).germ
    else 0
  prefixLeftFinite := by
    refine prefixLeftFinite_of_coord_sets
      (fun j : Fin m => if j = p then (lastExpSeries C p l sign).support else {0})
      (fun j M => by
        by_cases hj : j = p
        · rw [ite_eq_left hj]; exact (lastExpSeries C p l sign).left_finite M
        · rw [ite_eq_right hj]; exact (Set.finite_singleton 0).subset Set.inter_subset_left) ?_
    intro ν hν j
    simp only [Function.mem_support] at hν
    by_cases hpre : ∀ i : Fin m, i ≠ p → exponentCoordinates m ν i = 0
    · rw [ite_eq_left hpre] at hν
      by_cases hj : j = p
      · subst hj
        rw [ite_eq_left rfl]
        by_contra hns
        exact hν ((lastExpSeries C j l sign).absent_germ _ hns)
      · rw [ite_eq_right hj, Set.mem_singleton_iff]
        exact hpre j hj
    · rw [ite_eq_right hpre] at hν
      exact absurd rfl hν

open Classical in
private def lastExpTree (C : PacketCore Tag F n b) (p : Fin m) (hlast : p.val + 1 = m)
    (l : Fin m) : PacketTree m n b where
  children := fun sign j α =>
    if j = p ∧ α = 0 then (lastExpSeries C p l sign).support else {0}
  children_left_finite := fun sign j α M => by
    by_cases h : j = p ∧ α = 0
    · rw [ite_eq_left h]; exact (lastExpSeries C p l sign).left_finite M
    · rw [ite_eq_right h]; exact (Set.finite_singleton 0).subset Set.inter_subset_left
  array := fun sign => lastExpArray C p l sign
  absent_leaf := by
    intro sign ν j hout
    show (if ∀ i : Fin m, i ≠ p → exponentCoordinates m (exponentOfCoordinates m ν) i = 0 then
      ((lastExpSeries C p l sign).coef (exponentCoordinates m (exponentOfCoordinates m ν) p)).germ
    else 0) = 0
    rw [exponentCoordinates_ofCoordinates]
    by_cases hpre : ∀ i : Fin m, i ≠ p → ν i = 0
    · rw [ite_eq_left hpre]
      by_cases hj : j = p
      · have htake : PacketLabel.takePrefix ν p = 0 := by
          funext i
          exact hpre ⟨i.val, lt_trans i.isLt p.isLt⟩ (Fin.ne_of_lt i.isLt)
        have hout' : ν p ∉ (lastExpSeries C p l sign).support := by
          subst hj
          have hcond : j = j ∧ PacketLabel.takePrefix ν j = 0 := ⟨rfl, htake⟩
          change ν j ∉ (if j = j ∧ PacketLabel.takePrefix ν j = 0 then (lastExpSeries C j l sign).support else {0}) at hout
          rwa [ite_eq_left hcond] at hout
        exact (lastExpSeries C p l sign).absent_germ (ν p) hout'
      · have h0 : ν j = 0 := hpre j hj
        have hcond : ¬ (j = p ∧ PacketLabel.takePrefix ν j = 0) := fun hc => hj hc.1
        change ν j ∉ (if j = p ∧ PacketLabel.takePrefix ν j = 0 then (lastExpSeries C p l sign).support else {0}) at hout
        rw [ite_eq_right hcond, Set.mem_singleton_iff] at hout
        exact absurd h0 hout
    · rw [ite_eq_right hpre]

open Classical in
private def lastExpRaw (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m)
    (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) :=
  if α = ⟨p.castSucc, (0 : Space p.val)⟩ then
    liftedExp (C.background sign p l)
  else if h : α.1.val = m ∧ ∀ (j : Fin α.1.val), j.val < p.val → α.2 j = 0 then
    ((lastExpSeries C p l sign).coef (α.2 ⟨p.val, h.1.symm ▸ p.isLt⟩)).fn
  else
    liftedConstant Tag (n + k) 0

private theorem lastExpRaw_root (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m)
    (sign : Bool) :
    lastExpRaw C p l sign ⟨p.castSucc, (0 : Space p.val)⟩ =
      liftedExp (C.background sign p l) := by
  classical
  unfold lastExpRaw
  rw [ite_eq_left rfl]

private theorem lastExpRaw_band_other (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hne : (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨p.castSucc, (0 : Space p.val)⟩) :
    lastExpRaw C p l sign ⟨j.castSucc, α⟩ = liftedConstant Tag (n + k) 0 := by
  classical
  have hnm : ¬ ((⟨j.castSucc, α⟩ : PacketLabel m).1.val = m ∧
      ∀ (i : Fin (⟨j.castSucc, α⟩ : PacketLabel m).1.val), i.val < p.val → α i = 0) :=
    fun h => Nat.ne_of_lt j.isLt h.1
  unfold lastExpRaw
  rw [ite_eq_right hne, dite_eq_right hnm]

private theorem lastExpRaw_leaf_of_zero_before (C : PacketCore Tag F n b) (p : Fin m)
    (l : Fin m) (sign : Bool) (ν : Space m)
    (h : ∀ j : Fin m, j.val < p.val → ν j = 0) :
    lastExpRaw C p l sign (PacketLabel.leaf m ν) =
      ((lastExpSeries C p l sign).coef (ν p)).fn := by
  classical
  have hne : PacketLabel.leaf m ν ≠ ⟨p.castSucc, (0 : Space p.val)⟩ := by
    intro heq
    have := congrArg (fun x : PacketLabel m => x.1.val) heq
    exact Nat.ne_of_gt p.isLt this
  have hcond : (PacketLabel.leaf m ν).1.val = m ∧
      ∀ (j : Fin (PacketLabel.leaf m ν).1.val), j.val < p.val → (PacketLabel.leaf m ν).2 j = 0 :=
    ⟨rfl, h⟩
  unfold lastExpRaw
  rw [ite_eq_right hne, dite_eq_left hcond]
  rfl

private theorem lastExpRaw_leaf_of_not_zero_before (C : PacketCore Tag F n b) (p : Fin m)
    (l : Fin m) (sign : Bool) (ν : Space m)
    (h : ¬ ∀ j : Fin m, j.val < p.val → ν j = 0) :
    lastExpRaw C p l sign (PacketLabel.leaf m ν) =
      liftedConstant Tag (n + k) 0 := by
  classical
  have hne : PacketLabel.leaf m ν ≠ ⟨p.castSucc, (0 : Space p.val)⟩ := by
    intro heq
    have := congrArg (fun x : PacketLabel m => x.1.val) heq
    exact Nat.ne_of_gt p.isLt this
  have hcond : ¬ ((PacketLabel.leaf m ν).1.val = m ∧
      ∀ (j : Fin (PacketLabel.leaf m ν).1.val), j.val < p.val → (PacketLabel.leaf m ν).2 j = 0) :=
    fun hc => h hc.2
  unfold lastExpRaw
  rw [ite_eq_right hne, dite_eq_right hcond]

private theorem lastExpRaw_child_zero (C : PacketCore Tag F n b) (p : Fin m)
    (hlast : p.val + 1 = m) (l : Fin m) (sign : Bool) (a : ℝ) :
    lastExpRaw C p l sign (PacketLabel.child p (0 : Space p.val) a) =
      ((lastExpSeries C p l sign).coef a).fn := by
  rw [child_zero_eq_leaf p hlast a,
    lastExpRaw_leaf_of_zero_before C p l sign (lastLeaf p a)
      (fun j hj => lastLeaf_ne p a (Fin.ne_of_lt hj)),
    lastLeaf_self]

private theorem lt_iff_ne_of_last (p : Fin m) (hlast : p.val + 1 = m) (j : Fin m) :
    j.val < p.val ↔ j ≠ p :=
  ⟨Fin.ne_of_lt, fun hne => Nat.lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hne)⟩

open Classical in
private def lastExpCoefficient (C : PacketCore Tag F n b) (p : Fin m) (l : Fin m)
    (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b ((lastExpArray C p l sign).coeff (exponentOfCoordinates m ν)) :=
  if h : ∀ j : Fin m, j ≠ p → ν j = 0 then
    ordinaryCoefficientRewrite
      (by
        show ((lastExpSeries C p l sign).coef (ν p)).germ =
          if ∀ j : Fin m, j ≠ p → exponentCoordinates m (exponentOfCoordinates m ν) j = 0 then
            ((lastExpSeries C p l sign).coef (exponentCoordinates m (exponentOfCoordinates m ν) p)).germ
          else 0
        rw [exponentCoordinates_ofCoordinates, ite_eq_left h])
      ((lastExpSeries C p l sign).coef (ν p)).ord
  else
    ordinaryCoefficientRewrite
      (by
        show (0 : ComplexOrdinaryGerm b) =
          if ∀ j : Fin m, j ≠ p → exponentCoordinates m (exponentOfCoordinates m ν) j = 0 then
            ((lastExpSeries C p l sign).coef (exponentCoordinates m (exponentOfCoordinates m ν) p)).germ
          else 0
        rw [exponentCoordinates_ofCoordinates, ite_eq_right h])
      (ordinaryCoefficientZero n b)

private def lastExpAtlas (C : PacketCore Tag F n b) (p : Fin m) (hp0 : 0 < p.val)
    (hlast : p.val + 1 = m) (l : Fin m) : PacketAtlas Tag F n b where
  tree := lastExpTree C p hlast l
  raw := lastExpRaw C p l
  raw_independent := by
    classical
    intro sign α
    unfold lastExpRaw
    split_ifs with h1 h2
    · subst h1
      intro r x y hx hy hord hfree
      show Complex.exp ((C.background sign p l).value r x) =
        Complex.exp ((C.background sign p l).value r y)
      exact congrArg Complex.exp (C.background_independent sign p l r x y hx hy hord hfree)
    · exact mkLeafFn_independentBefore C p l sign _ _ _ _
    · exact fun _ _ _ _ _ _ _ => rfl
  central := liftedConstant Tag (n + k) 0
  central_holomorphic := fun _ => analyticOnNhd_const
  root_coverage := by
    intro sign r x hx
    have hne : PacketLabel.root m ≠ ⟨p.castSucc, (0 : Space p.val)⟩ := by
      intro heq
      have : (0 : ℕ) = p.val := congrArg (fun y : PacketLabel m => y.1.val) heq
      omega
    have h0 : lastExpRaw C p l sign (PacketLabel.root m) = liftedConstant Tag (n + k) 0 :=
      lastExpRaw_band_other C p l sign ⟨0, by omega⟩ Fin.elim0 hne
    revert r hx
    rw [h0]
    intro r _
    exact ⟨⟨r, Set.mem_univ x, rfl⟩⟩
  root_identity := by
    intro sign lift x r s
    have hne : PacketLabel.root m ≠ ⟨p.castSucc, (0 : Space p.val)⟩ := by
      intro heq
      have : (0 : ℕ) = p.val := congrArg (fun y : PacketLabel m => y.1.val) heq
      omega
    have h0 : lastExpRaw C p l sign (PacketLabel.root m) = liftedConstant Tag (n + k) 0 :=
      lastExpRaw_band_other C p l sign ⟨0, by omega⟩ Fin.elim0 hne
    revert r
    rw [h0]
    intro r
    rfl
  coefficient := lastExpCoefficient C p l
  terminal_identity := by
    classical
    intro sign ν
    by_cases h : ∀ j : Fin m, j ≠ p → ν j = 0
    · have hlt : ∀ j : Fin m, j.val < p.val → ν j = 0 :=
        fun j hj => h j (Fin.ne_of_lt hj)
      rw [lastExpRaw_leaf_of_zero_before C p l sign ν hlt]
      unfold lastExpCoefficient
      rw [dite_eq_left h]
      intro r x _ _
      rfl
    · have hlt : ¬ ∀ j : Fin m, j.val < p.val → ν j = 0 := by
        intro hc
        exact h fun j hj => hc j ((lt_iff_ne_of_last p hlast j).mpr hj)
      rw [lastExpRaw_leaf_of_not_zero_before C p l sign ν hlt]
      unfold lastExpCoefficient
      rw [dite_eq_right h]
      intro r x _ _
      rfl
  absent_raw := by
    classical
    intro sign j α a ha
    change a ∉ (if j = p ∧ α = 0 then (lastExpSeries C p l sign).support else {0}) at ha
    by_cases hjp : j = p ∧ α = 0
    · rcases hjp with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩] at ha
      rw [lastExpRaw_child_zero C j hlast l sign a]
      intro r x _
      show ((lastExpSeries C j l sign).coef a).ord.value (ordinaryProjection x) = 0
      rw [(lastExpSeries C j l sign).absent_ord a ha]
    · rw [ite_eq_right hjp, Set.mem_singleton_iff] at ha
      have hne_root : PacketLabel.child j α a ≠ ⟨p.castSucc, (0 : Space p.val)⟩ := by
        intro heq
        have hjval : j.val + 1 = p.val :=
          congrArg (fun y : PacketLabel m => y.1.val) heq
        have hlast_zero : a = 0 := by
          rcases p with ⟨pv, hpv⟩
          dsimp only [PacketLabel.child] at hjval heq
          subst hjval
          have h2 : Fin.snoc α a = (0 : Space (j.val + 1)) := Sigma.mk.inj_iff.mp heq |>.2 |> eq_of_heq
          have h3 := congrFun h2 (Fin.last j.val)
          simpa only [Fin.snoc_last, Pi.zero_apply] using h3
        exact ha hlast_zero
      have hnot_leaf : ¬ ((PacketLabel.child j α a).1.val = m ∧
          ∀ (i : Fin (PacketLabel.child j α a).1.val),
            i.val < p.val → (PacketLabel.child j α a).2 i = 0) := by
        rintro ⟨hm, hzero⟩
        have hjeq : j = p := Fin.ext (by dsimp [PacketLabel.child] at hm; omega)
        subst hjeq
        apply hjp
        refine ⟨rfl, funext fun i => ?_⟩
        have hi := hzero ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt
        simpa [PacketLabel.child, Fin.snoc, i.isLt] using hi
      have hraw : lastExpRaw C p l sign (PacketLabel.child j α a) =
          liftedConstant Tag (n + k) 0 := by
        unfold lastExpRaw
        rw [ite_eq_right hne_root, dite_eq_right hnot_leaf]
      rw [hraw]
      intro _ _ _
      rfl

private theorem lastExpAtlas_formula (C : PacketCore Tag F n b) (p : Fin m) (hp0 : 0 < p.val)
    (hlast : p.val + 1 = m) (l : Fin m) (sign : Bool) (α : PacketLabel m) :
    ∃ f : PacketFormula C, LocalPacketFormula C ((lastExpAtlas C p hp0 hlast l).raw sign α) f := by
  classical
  show ∃ f : PacketFormula C, LocalPacketFormula C (lastExpRaw C p l sign α) f
  unfold lastExpRaw
  split_ifs with h1 h2
  · refine ⟨.exp (.atom (.background sign p l)), ⟨fun r x hx => ?_⟩⟩
    refine ⟨(C.background sign p l).domain r,
      fun _ => (C.background sign p l).value r,
      (C.background sign p l).domain_open r, hx, fun _ hy => hy, ?_,
      fun _ _ => trivial, fun _ _ => rfl⟩
    intro a ha
    simp only [PacketFormula.atoms, List.mem_singleton] at ha
    subst ha
    exact ⟨r, rfl, fun _ hy => hy, fun _ _ => rfl⟩
  · exact ⟨_, ((lastExpSeries C p l sign).coef _).localFormula⟩
  · refine ⟨.constant 0, ⟨fun r x _ => ⟨Set.univ, fun _ _ => 0, isOpen_univ,
      Set.mem_univ x, Subset.rfl, ?_, fun _ _ => trivial, fun _ _ => rfl⟩⟩⟩
    intro a ha
    simp [PacketFormula.atoms] at ha

/-!
## Section 5a: Ordinary room cutting and the demand of the last-band exponential tail
-/

private def germPoint (b : Space n) : ComplexSpace n := fun j => (b j : ℂ)

open Classical in
private def domainRadius (b : Space n) (D : Set (ComplexSpace n)) : ℝ :=
  if h : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (germPoint b) (3 * r) ⊆ D then h.choose else 1

private theorem domainRadius_pos (b : Space n) (D : Set (ComplexSpace n)) :
    0 < domainRadius b D := by
  unfold domainRadius
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

private theorem domainRadius_closedBall_subset (D : Set (ComplexSpace n)) (hD : IsOpen D)
    (hb : germPoint b ∈ D) :
    Metric.closedBall (germPoint b) (3 * domainRadius b D) ⊆ D := by
  have hex : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (germPoint b) (3 * r) ⊆ D := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD (germPoint b) hb
    refine ⟨(ε / 2) / 3, div_pos (half_pos hε) (by linarith), ?_⟩
    have h3r : 3 * ((ε / 2) / 3) = ε / 2 := by
      rw [mul_div_assoc']
      exact mul_div_cancel_left₀ (ε / 2) three_ne_zero
    have hlt : 3 * ((ε / 2) / 3) < ε := by
      rw [h3r]
      exact half_lt_self hε
    exact (Metric.closedBall_subset_ball hlt).trans hball
  unfold domainRadius
  split_ifs with h
  · exact h.choose_spec.2
  · exact absurd hex h

private theorem foldr_min_le_of_mem {l : List ℝ} {a z : ℝ} (ha : a ∈ l) :
    l.foldr min z ≤ a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [List.mem_cons] at ha
    simp only [List.foldr_cons]
    rcases ha with rfl | ha
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih ha)

private theorem foldr_min_le_init (l : List ℝ) (z : ℝ) : l.foldr min z ≤ z := by
  induction l with
  | nil => exact le_rfl
  | cons _ l ih =>
    simp only [List.foldr_cons]
    exact (min_le_right _ _).trans ih

private theorem le_foldr_min {l : List ℝ} {z c : ℝ} (hz : c ≤ z) (hl : ∀ a ∈ l, c ≤ a) :
    c ≤ l.foldr min z := by
  induction l with
  | nil => exact hz
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact le_min (hl a (by simp)) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

private theorem foldr_min_pos {l : List ℝ} {z : ℝ} (hz : 0 < z) (hl : ∀ a ∈ l, 0 < a) :
    0 < l.foldr min z := by
  induction l with
  | nil => exact hz
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact lt_min (hl a (by simp)) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

private def ordinaryRoomCut (O : OrdinaryRoom n b) (ρ : ℝ) (hρ : 0 < ρ) : OrdinaryRoom n b where
  smaller := O.smaller ∩ Metric.ball (germPoint b) ρ
  larger := O.larger ∩ Metric.ball (germPoint b) (2 * ρ)
  smaller_open := O.smaller_open.inter Metric.isOpen_ball
  larger_open := O.larger_open.inter Metric.isOpen_ball
  smaller_convex := O.smaller_convex.inter (convex_ball _ _)
  larger_convex := O.larger_convex.inter (convex_ball _ _)
  contains_germ := ⟨O.contains_germ, Metric.mem_ball_self hρ⟩
  compact_closure := O.compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono Set.inter_subset_left)
  larger_compact_closure := O.larger_compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono Set.inter_subset_left)
  closure_inside := by
    intro x hx
    have h1 : x ∈ closure O.smaller := closure_mono Set.inter_subset_left hx
    have h2 : x ∈ Metric.closedBall (germPoint b) ρ :=
      Metric.closure_ball_subset_closedBall (closure_mono Set.inter_subset_right hx)
    refine ⟨O.closure_inside h1, ?_⟩
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at h2
    linarith
  slack := min O.slack ρ
  slack_positive := lt_min O.slack_positive hρ
  slack_ball := by
    intro x hx y hy
    have h1 : x ∈ closure O.smaller := closure_mono Set.inter_subset_left hx
    have h2 : x ∈ Metric.closedBall (germPoint b) ρ :=
      Metric.closure_ball_subset_closedBall (closure_mono Set.inter_subset_right hx)
    rw [Metric.mem_ball] at hy
    refine ⟨O.slack_ball x h1 (Metric.mem_ball.mpr (lt_of_lt_of_le hy (min_le_left _ _))), ?_⟩
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at h2
    have := dist_triangle y x (germPoint b)
    have := min_le_right O.slack ρ
    linarith

private theorem cut_proof_irrel (O : OrdinaryRoom n b) (ρ : ℝ) (h₁ h₂ : 0 < ρ) :
    ordinaryRoomCut O ρ h₁ = ordinaryRoomCut O ρ h₂ := by
  unfold ordinaryRoomCut
  congr

private theorem packetRequest_eq_of_data {A B : PacketRequest m n k b}
    (hlabels : A.labels = B.labels)
    (hjoins : A.retainedJoins = B.retainedJoins)
    (huses : A.domainUses = B.domainUses)
    (hside : A.minimumSideWeight = B.minimumSideWeight)
    (heps : A.maximumJoinEpsilon = B.maximumJoinEpsilon)
    (hderiv : A.derivatives = B.derivatives)
    (htrans : A.transitions = B.transitions)
    (hnorm : A.normalizations = B.normalizations)
    (hjet : A.jetOrder = B.jetOrder)
    (htaylor : A.taylorOrder = B.taylorOrder)
    (hback : A.backstep = B.backstep)
    (hang : A.angularBufferPowers = B.angularBufferPowers)
    (hsafe : A.safeIntervalLength = B.safeIntervalLength)
    (hcollar : A.collarWindowConstant = B.collarWindowConstant)
    (hord : A.ordinary = B.ordinary)
    (hreq : A.ordinaryDomainRequirements = B.ordinaryDomainRequirements) : A = B := by
  rcases A with ⟨a_labels, a_joins, a_uses, a_side, a_side_pos, a_eps, a_eps_pos, a_deriv,
    a_deriv_sub, a_trans, a_norm, a_jet, a_tay, a_back, a_back_nn, a_ang, a_safe, a_safe_pos,
    a_collar, a_collar_pos, a_ord, a_req⟩
  rcases B with ⟨b_labels, b_joins, b_uses, b_side, b_side_pos, b_eps, b_eps_pos, b_deriv,
    b_deriv_sub, b_trans, b_norm, b_jet, b_tay, b_back, b_back_nn, b_ang, b_safe, b_safe_pos,
    b_collar, b_collar_pos, b_ord, b_req⟩
  subst hlabels hjoins huses hside heps hderiv htrans hnorm hjet htaylor hback hang hsafe
    hcollar hord hreq
  congr

private def labelLeafCoord (p : Fin m) (α : PacketLabel m) : ℝ :=
  if h : p.val < α.1.val then α.2 ⟨p.val, h⟩ else 0

private lemma labelLeafCoord_leaf (p : Fin m) (ν : Space m) :
    labelLeafCoord p (PacketLabel.leaf m ν) = ν p := by
  unfold labelLeafCoord
  have hlt : p.val < (PacketLabel.leaf m ν).1.val := p.isLt
  rw [dite_eq_left hlt]
  rfl

private def deeperTransition (t : TransitionRequest m) : TransitionRequest m :=
  { t with budget := t.budget + 1 }

open Classical in
private def lastExpCutoffAtoms (C : PacketCore Tag F n b) (p l : Fin m)
    (sign : Bool) (P : ℝ) : List ℝ :=
  0 :: (((C.backgroundAtlas l).tree.children_left_finite sign p 0 P).toFinset.toList ++
    (((lastExpSeries C p l sign).terms P).toList.flatMap
      (fun c' => ((lastExpSeries C p l sign).coef c').atoms)))

open Classical in
private def lastExpAtoms (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) : List (Bool × ℝ) :=
  (R.labels.toList.flatMap (fun x =>
    (((lastExpSeries C p l x.1).coef (labelLeafCoord p x.2)).atoms.map (fun b₀ => (x.1, b₀))))) ++
  (R.domainUses.flatMap (fun u =>
    (((lastExpSeries C p l u.sign).coef (labelLeafCoord p u.label)).atoms.map
      (fun b₀ => (u.sign, b₀))))) ++
  ((R.transitions ++ R.transitions.map deeperTransition).flatMap (fun t =>
    [true, false].flatMap (fun sign =>
      (lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)).map (fun b₀ => (sign, b₀)))))

private def atomRadius (C : PacketCore Tag F n b) (p l : Fin m) (sb : Bool × ℝ) : ℝ :=
  domainRadius b ((C.backgroundAtlas l).coefficient sb.1 (lastLeaf p sb.2)).domain

private theorem atomRadius_pos (C : PacketCore Tag F n b) (p l : Fin m) (sb : Bool × ℝ) :
    0 < atomRadius C p l sb :=
  domainRadius_pos _ _

private def lastExpRadius (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) : ℝ :=
  ((lastExpAtoms C p l R).map (atomRadius C p l)).foldr min 1

private theorem lastExpRadius_pos (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) : 0 < lastExpRadius C p l R := by
  unfold lastExpRadius
  refine foldr_min_pos one_pos ?_
  intro a ha
  obtain ⟨sb, _, rfl⟩ := List.mem_map.mp ha
  exact atomRadius_pos C p l sb

private theorem lastExpRadius_le_one (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) : lastExpRadius C p l R ≤ 1 :=
  foldr_min_le_init _ _

private theorem lastExpRadius_le_of_mem (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) {sb : Bool × ℝ} (hsb : sb ∈ lastExpAtoms C p l R) :
    lastExpRadius C p l R ≤ atomRadius C p l sb :=
  foldr_min_le_of_mem (List.mem_map.mpr ⟨sb, hsb, rfl⟩)

private theorem closedBall_subset_ord_domain_of_atoms (C : PacketCore Tag F n b) (p l : Fin m)
    (sign : Bool) (X : LeafCoef C p l sign) {r : ℝ}
    (hr : ∀ b₀ ∈ X.atoms, r ≤ atomRadius C p l (sign, b₀)) :
    Metric.closedBall (germPoint b) (3 * r) ⊆ X.ord.domain := by
  intro y hy
  apply X.atoms_domain y
  intro b₀ hb₀
  let D := ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain
  have hD : Metric.closedBall (germPoint b) (3 * domainRadius b D) ⊆ D :=
    domainRadius_closedBall_subset D
      ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain_open
      ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).contains_germ
  have hr' : r ≤ domainRadius b D := hr b₀ hb₀
  apply hD
  exact Metric.closedBall_subset_closedBall (by linarith) hy

private theorem closedBall_subset_bg_domain_of_le (C : PacketCore Tag F n b) (p l : Fin m)
    (sign : Bool) (b₀ : ℝ) {r : ℝ} (hr : r ≤ atomRadius C p l (sign, b₀)) :
    Metric.closedBall (germPoint b) (3 * r) ⊆
      ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain := by
  let D := ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain
  have hD : Metric.closedBall (germPoint b) (3 * domainRadius b D) ⊆ D :=
    domainRadius_closedBall_subset D
      ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain_open
      ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).contains_germ
  have hr' : r ≤ domainRadius b D := hr
  exact (Metric.closedBall_subset_closedBall (by linarith)).trans hD

open Classical in
private def lastExpExtraUses (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  ([true, false].map (fun sign =>
    (⟨sign, ⟨p.castSucc, 0⟩, some l, p, .band⟩ : PacketDomainUse m))) ++
  ((R.domainUses.filter (fun u => decide (u.backgroundNode = none))).flatMap (fun u =>
    (((lastExpSeries C p l u.sign).coef (labelLeafCoord p u.label)).atoms.map (fun b₀ =>
      (⟨u.sign, PacketLabel.leaf m (lastLeaf p b₀), some l, u.owner, u.region⟩ :
        PacketDomainUse m))))) ++
  ((R.transitions ++ R.transitions.map deeperTransition).flatMap (fun t =>
    [true, false].flatMap (fun sign =>
      (lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)).map (fun b₀ =>
        (⟨sign, PacketLabel.leaf m (lastLeaf p b₀), some l, p, .fringe⟩ : PacketDomainUse m)))))

private theorem lastExpExtraUses_node (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) {u : PacketDomainUse m} (hu : u ∈ lastExpExtraUses C p l R) :
    u.backgroundNode = some l := by
  unfold lastExpExtraUses at hu
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hu
  rcases hu with (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl

open Classical in
private def lastExpDemand (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ {(true, ⟨p.castSucc, 0⟩), (false, ⟨p.castSucc, 0⟩)}
    domainUses := R.domainUses ++ lastExpExtraUses C p l R
    transitions := R.transitions ++ R.transitions.map deeperTransition
    ordinary := ordinaryRoomCut R.ordinary (lastExpRadius C p l R) (lastExpRadius_pos C p l R) }

private theorem lastExpAtoms_subset_of_refines (C : PacketCore Tag F n b) (p l : Fin m)
    {L R : PacketRequest m n k b} (h : L.Refines R) :
    ∀ sb ∈ lastExpAtoms C p l L, sb ∈ lastExpAtoms C p l R := by
  rcases h with ⟨hlab, _, _, huses, _, _, htrans, _, _, _, _, _, _⟩
  intro sb hsb
  unfold lastExpAtoms at hsb ⊢
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hsb ⊢
  rcases hsb with (⟨x, hx, b₀, hb₀, rfl⟩ | ⟨u, hu, b₀, hb₀, rfl⟩) | ⟨t, ht, sign, hs, b₀, hb₀, rfl⟩
  · exact Or.inl (Or.inl ⟨x, hlab hx, b₀, hb₀, rfl⟩)
  · exact Or.inl (Or.inr ⟨u, huses u hu, b₀, hb₀, rfl⟩)
  · refine Or.inr ⟨t, ?_, sign, hs, b₀, hb₀, rfl⟩
    rcases ht with ht | ⟨t₀, ht₀, rfl⟩
    · exact Or.inl (htrans t ht)
    · exact Or.inr ⟨t₀, htrans t₀ ht₀, rfl⟩

private theorem lastExpRadius_le_of_refines (C : PacketCore Tag F n b) (p l : Fin m)
    {L R : PacketRequest m n k b} (h : L.Refines R) :
    lastExpRadius C p l R ≤ lastExpRadius C p l L := by
  unfold lastExpRadius
  refine le_foldr_min (lastExpRadius_le_one C p l R) ?_
  intro a ha
  obtain ⟨sb, hsb, rfl⟩ := List.mem_map.mp ha
  exact lastExpRadius_le_of_mem C p l R (lastExpAtoms_subset_of_refines C p l h sb hsb)

private theorem lastExpDemand_refines (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) : R.Refines (lastExpDemand C p l R) := by
  refine ⟨Finset.subset_union_left, subset_rfl, subset_rfl,
    fun u hu => List.mem_append_left _ hu, le_rfl, fun _ => le_rfl,
    fun t ht => List.mem_append_left _ ht, subset_rfl, le_rfl, le_rfl, le_rfl,
    Set.inter_subset_left, Set.inter_subset_left, fun _ h => h⟩

private theorem lastExpDemand_guarded (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) (hG : TailUsesGuarded R) :
    TailUsesGuarded (lastExpDemand C p l R) := by
  intro u hu hnone
  simp only [lastExpDemand, List.mem_append] at hu
  rcases hu with hu | hu
  · exact hG u hu hnone
  · have hsome := lastExpExtraUses_node C p l R hu
    rw [hsome] at hnone
    cases hnone

private theorem lastExpDemand_loose (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) : RequestControlsLoose (lastExpDemand C p l R) R :=
  ⟨rfl, subset_rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl⟩

private theorem lastExpDemand_raiseSideWeight (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) (W : ℝ) :
    lastExpDemand C p l (R.raiseSideWeight W) = (lastExpDemand C p l R).raiseSideWeight W := by
  apply packetRequest_eq_of_data
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cut_proof_irrel R.ordinary (lastExpRadius C p l R)
      (lastExpRadius_pos C p l (R.raiseSideWeight W)) (lastExpRadius_pos C p l R)
  · rfl

private theorem lastExpDemand_growthExtension (C : PacketCore Tag F n b) (p l : Fin m)
    {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    (lastExpDemand C p l L).GrowthExtension (lastExpDemand C p l R) := by
  rcases h.refines with ⟨hlab, hjoin, hder, huse, hside, heps, htrans, hnorm, hjet, htay, hback,
    hsm, hlg, hrq⟩
  have hρ : lastExpRadius C p l R ≤ lastExpRadius C p l L :=
    lastExpRadius_le_of_refines C p l h.refines
  have h2 : 2 * lastExpRadius C p l R ≤ 2 * lastExpRadius C p l L :=
    mul_le_mul_of_nonneg_left hρ (by linarith)
  refine ⟨?_, h.retainedJoins, h.derivatives, h.maximumJoinEpsilon, h.normalizations, h.jetOrder,
    h.taylorOrder, h.backstep, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant⟩
  refine ⟨Finset.union_subset_union_left hlab, hjoin, hder, ?_, hside, heps, ?_, hnorm, hjet, htay,
    hback, ?_, ?_, hrq⟩
  · intro u hu
    simp only [lastExpDemand, List.mem_append] at hu ⊢
    rcases hu with hu | hu
    · exact Or.inl (huse u hu)
    · refine Or.inr ?_
      unfold lastExpExtraUses at hu ⊢
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hu ⊢
      rcases hu with (hu | ⟨v, ⟨hv, hvnone⟩, b₀, hb₀, rfl⟩) | ⟨t, ht, sign, hs, b₀, hb₀, rfl⟩
      · exact Or.inl (Or.inl hu)
      · exact Or.inl (Or.inr ⟨v, ⟨huse v hv, hvnone⟩, b₀, hb₀, rfl⟩)
      · refine Or.inr ⟨t, ?_, sign, hs, b₀, hb₀, rfl⟩
        rcases ht with ht | ⟨t₀, ht₀, rfl⟩
        · exact Or.inl (htrans t ht)
        · exact Or.inr ⟨t₀, htrans t₀ ht₀, rfl⟩
  · intro t ht
    simp only [lastExpDemand, List.mem_append, List.mem_map] at ht ⊢
    rcases ht with ht | ⟨t₀, ht₀, rfl⟩
    · exact Or.inl (htrans t ht)
    · exact Or.inr ⟨t₀, htrans t₀ ht₀, rfl⟩
  · simpa [lastExpDemand, ordinaryRoomCut] using
      Set.inter_subset_inter hsm (Metric.ball_subset_ball hρ)
  · simpa [lastExpDemand, ordinaryRoomCut] using
      Set.inter_subset_inter hlg (Metric.ball_subset_ball h2)

/- Proof sketch. The `Refines` part of `lastExpDemand_growthExtension` just above, verbatim: unpack `h`, take
`hρ := lastExpRadius_le_of_refines C p l h`, and give the fourteen conjuncts as the inner `refine` there
(labels by `Finset.union_subset_union_left`, the extra uses and deeper transitions by the same case splits, the
rooms by `Set.inter_subset_inter` with `Metric.ball_subset_ball hρ` and its double).
Source: 04-calculus.tex:101–127,356–390. -/
/-- The demand of the last-band exponential tail is monotone in the request.
Source: 04-calculus.tex:101–127,356–390; 03-separation.tex:91–112. -/
private theorem lastExpDemand_mono (C : PacketCore Tag F n b) (p l : Fin m)
    {L R : PacketRequest m n k b} (h : L.Refines R) :
    (lastExpDemand C p l L).Refines (lastExpDemand C p l R) := by
  have hρ : lastExpRadius C p l R ≤ lastExpRadius C p l L :=
    lastExpRadius_le_of_refines C p l h
  have h2 : 2 * lastExpRadius C p l R ≤ 2 * lastExpRadius C p l L :=
    mul_le_mul_of_nonneg_left hρ (by linarith)
  rcases h with ⟨hlab, hjoin, hder, huse, hside, heps, htrans, hnorm, hjet, htay, hback,
    hsm, hlg, hrq⟩
  refine ⟨Finset.union_subset_union_left hlab, hjoin, hder, ?_, hside, heps, ?_, hnorm, hjet,
    htay, hback, ?_, ?_, hrq⟩
  · intro u hu
    simp only [lastExpDemand, List.mem_append] at hu ⊢
    rcases hu with hu | hu
    · exact Or.inl (huse u hu)
    · refine Or.inr ?_
      unfold lastExpExtraUses at hu ⊢
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hu ⊢
      rcases hu with (hu | ⟨v, ⟨hv, hvnone⟩, b₀, hb₀, rfl⟩) | ⟨t, ht, sign, hs, b₀, hb₀, rfl⟩
      · exact Or.inl (Or.inl hu)
      · exact Or.inl (Or.inr ⟨v, ⟨huse v hv, hvnone⟩, b₀, hb₀, rfl⟩)
      · refine Or.inr ⟨t, ?_, sign, hs, b₀, hb₀, rfl⟩
        rcases ht with ht | ⟨t₀, ht₀, rfl⟩
        · exact Or.inl (htrans t ht)
        · exact Or.inr ⟨t₀, htrans t₀ ht₀, rfl⟩
  · intro t ht
    simp only [lastExpDemand, List.mem_append, List.mem_map] at ht ⊢
    rcases ht with ht | ⟨t₀, ht₀, rfl⟩
    · exact Or.inl (htrans t ht)
    · exact Or.inr ⟨t₀, htrans t₀ ht₀, rfl⟩
  · simpa [lastExpDemand, ordinaryRoomCut] using
      Set.inter_subset_inter hsm (Metric.ball_subset_ball hρ)
  · simpa [lastExpDemand, ordinaryRoomCut] using
      Set.inter_subset_inter hlg (Metric.ball_subset_ball h2)

/- Proof sketch. `lastExpDemand C p l R` is `R` with the two roots at `⟨p.castSucc, 0⟩`, the uses `lastExpExtraUses C p l R`
and the transitions with their `deeperTransition` copies, its room cut by `ordinaryRoomCut R.ordinary (lastExpRadius C p l R)`,
`lastExpRadius` the least `atomRadius` over `lastExpAtoms C p l R`, at most `1` (this file, Section 5a). Lists of an item
`x`: the base lists (`ItemDomainLists.baseTransition`, `baseLabel`, `baseUse` of `C`) of the uses and deeper transitions
that `x` generates, and the ball `Metric.ball (germPoint b) (atomRadius …)` of every atom of `lastExpAtoms` that `x`
generates (germ neighbourhoods: `atomRadius` is positive). The extra uses, deeper transitions and atoms are item-local
(`lastExpAtoms_subset_of_refines` reads them item by item) and finite. Parts 1–3: a new base item comes from a new item of
`R` (`PacketRequest.newLabel_domain_mem`, Blueprint/Pending/NewLabelDomains.lean); requirements are `R`'s. Part 4: an old
atom's radius is at least `lastExpRadius C p l L`; a new atom's ball contains `closure R.ordinary.larger`; so a point of
the earlier cut's larger box lying in `R.ordinary.larger` lies in the later cut's (as in `lastExpDemand_growthExtension`).
Source: 04-calculus.tex:101–127,356–390; Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
/-! ### Item lists of the last-band exponential demand

The base lists of an item are the balls about the germ point of the atoms that the item generates,
the terminal coefficient domains of the extra uses it generates, and the base core's lists of those
extra uses. The lists of a transition grow with its budget, and so do its cutoffs. -/

private def lastExpLabelAtoms (C : PacketCore Tag F n b) (p l : Fin m)
    (x : Bool × PacketLabel m) : List ℝ :=
  ((lastExpSeries C p l x.1).coef (labelLeafCoord p x.2)).atoms

private def lastExpUseAtoms (C : PacketCore Tag F n b) (p l : Fin m) (u : PacketDomainUse m) :
    List ℝ :=
  ((lastExpSeries C p l u.sign).coef (labelLeafCoord p u.label)).atoms

private def lastExpBall (C : PacketCore Tag F n b) (p l : Fin m) (sb : Bool × ℝ) :
    Set (ComplexSpace n) :=
  Metric.ball (germPoint b) (atomRadius C p l sb)

private theorem lastExpBall_nhds (C : PacketCore Tag F n b) (p l : Fin m) (sb : Bool × ℝ) :
    lastExpBall C p l sb ∈ 𝓝 (fun j => (b j : ℂ)) :=
  Metric.ball_mem_nhds _ (atomRadius_pos C p l sb)

private theorem coefficient_domain_nhds (C : PacketCore Tag F n b) (sign : Bool) (ν : Space m) :
    (C.coefficient sign ν).domain ∈ 𝓝 (fun j => (b j : ℂ)) :=
  (C.coefficient sign ν).domain_open.mem_nhds (C.coefficient sign ν).contains_germ

private def lastExpLeafDomain (C : PacketCore Tag F n b) (p : Fin m) (sign : Bool) (b₀ : ℝ) :
    Set (ComplexSpace n) :=
  (C.coefficient sign ((PacketLabel.leaf m (lastLeaf p b₀)).terminalExponent rfl)).domain

private theorem lastExpLeafDomain_nhds (C : PacketCore Tag F n b) (p : Fin m) (sign : Bool)
    (b₀ : ℝ) : lastExpLeafDomain C p sign b₀ ∈ 𝓝 (fun j => (b j : ℂ)) :=
  coefficient_domain_nhds C sign _

private def lastExpLeafUse (p l : Fin m) (sign : Bool) (b₀ : ℝ) (owner : Fin m)
    (region : PacketRegion) : PacketDomainUse m :=
  ⟨sign, PacketLabel.leaf m (lastLeaf p b₀), some l, owner, region⟩

private def lastExpCutElem (C : PacketCore Tag F n b) (p l : Fin m) (sign : Bool) (b₀ : ℝ) :
    List (Set (ComplexSpace n)) :=
  [lastExpBall C p l (sign, b₀), lastExpLeafDomain C p sign b₀] ++
    C.useDomains (lastExpLeafUse p l sign b₀ p PacketRegion.fringe)

private def lastExpCutItems (C : PacketCore Tag F n b) (p l : Fin m) (s : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  [true, false].flatMap (fun sign =>
    (lastExpCutoffAtoms C p l sign (max 0 s.budget + 1)).flatMap (lastExpCutElem C p l sign))

private def lastExpUseItems (C : PacketCore Tag F n b) (p l : Fin m) (u : PacketDomainUse m) :
    List (Set (ComplexSpace n)) :=
  (lastExpUseAtoms C p l u).flatMap (fun b₀ =>
    [lastExpBall C p l (u.sign, b₀), lastExpLeafDomain C p u.sign b₀] ++
      C.useDomains (lastExpLeafUse p l u.sign b₀ u.owner u.region))

private def lastExpLabelItems (C : PacketCore Tag F n b) (p l : Fin m)
    (x : Bool × PacketLabel m) : List (Set (ComplexSpace n)) :=
  (lastExpLabelAtoms C p l x).map (fun b₀ => lastExpBall C p l (x.1, b₀))

private theorem lastExpElem_nhds (C : PacketCore Tag F n b) (p l : Fin m) (sign : Bool) (b₀ : ℝ)
    (e : PacketDomainUse m) {U : Set (ComplexSpace n)}
    (hU : U ∈ [lastExpBall C p l (sign, b₀), lastExpLeafDomain C p sign b₀] ++ C.useDomains e) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_cons.mp h with rfl | h
    · exact lastExpBall_nhds C p l _
    · rw [List.mem_singleton.mp h]
      exact lastExpLeafDomain_nhds C p sign b₀
  · exact C.useDomains_nhds e U h

/-- The finitely many coefficient domains of the terminal children of a transition's window. -/
private theorem windowSet_finite (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    {U : Set (ComplexSpace n) | ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
      (a : ℝ), a < max 0 t.budget + 1 ∧
      ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) ∧
      U = (C.coefficient sign (α.terminalExponent hα)).domain}.Finite := by
  classical
  let D : Bool → PacketLabel m → Set (ComplexSpace n) := fun sign α =>
    if h : α.1 = Fin.last m then (C.coefficient sign (α.terminalExponent h)).domain else ∅
  have hA : ∀ sign : Bool, ((fun a => PacketLabel.child t.band t.prefixValues a) ''
      (C.tree.children sign t.band t.prefixValues ∩ Set.Iic (max 0 t.budget + 1))).Finite :=
    fun sign => (C.tree.children_left_finite sign t.band t.prefixValues _).image _
  have hB : ∀ sign : Bool, (⋃ j : Fin m, ⋃ l : Fin m,
      (fun a => PacketLabel.child j 0 a) ''
        ((C.backgroundAtlas l).tree.children sign j 0 ∩ Set.Iic (max 0 t.budget + 1))).Finite :=
    fun sign => Set.finite_iUnion fun j => Set.finite_iUnion fun l =>
      ((C.backgroundAtlas l).tree.children_left_finite sign j 0 _).image _
  refine (Set.finite_iUnion fun sign : Bool =>
    (((hA sign).union (hB sign)).image (D sign))).subset ?_
  rintro U ⟨sign, α, hα, a, ha, hcase, rfl⟩
  refine Set.mem_iUnion.mpr ⟨sign, α, ?_, ?_⟩
  · rcases hcase with ⟨_, hmem, rfl⟩ | ⟨j, l, hmem, rfl⟩
    · exact Set.mem_union_left _ ⟨a, ⟨hmem, ha.le⟩, rfl⟩
    · exact Set.mem_union_right _ (Set.mem_iUnion.mpr
        ⟨j, Set.mem_iUnion.mpr ⟨l, ⟨a, ⟨hmem, ha.le⟩, rfl⟩⟩⟩)
  · simp only [D, dif_pos hα]

private theorem mem_transitionWindowDomains_iff (C : PacketCore Tag F n b) (t : TransitionRequest m)
    (U : Set (ComplexSpace n)) :
    U ∈ PacketRequest.transitionWindowDomains C t ↔
      ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m) (a : ℝ),
        a < max 0 t.budget + 1 ∧
        ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
            α = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
            α = PacketLabel.child j 0 a) ∧
        U = (C.coefficient sign (α.terminalExponent hα)).domain := by
  unfold PacketRequest.transitionWindowDomains
  rw [dif_pos (windowSet_finite C t), Finset.mem_toList, Set.Finite.mem_toFinset]
  rfl

private theorem windowDomains_mono (C : PacketCore Tag F n b) (s : TransitionRequest m) {B : ℝ}
    (hB : s.budget ≤ B) {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.transitionWindowDomains C s) :
    U ∈ PacketRequest.transitionWindowDomains C {s with budget := B} := by
  rw [mem_transitionWindowDomains_iff] at hU ⊢
  obtain ⟨sign, α, hα, a, ha, hcase, hU⟩ := hU
  have hB' : max 0 s.budget + 1 ≤ max 0 B + 1 := by
    linarith [max_le_max (le_refl (0 : ℝ)) hB]
  exact ⟨sign, α, hα, a, lt_of_lt_of_le ha hB', hcase, hU⟩

private theorem lastExpWindow_nhds (C : PacketCore Tag F n b) (s : TransitionRequest m)
    {U : Set (ComplexSpace n)} (hU : U ∈ PacketRequest.transitionWindowDomains C s) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  obtain ⟨sign, α, hα, a, -, -, rfl⟩ := (mem_transitionWindowDomains_iff C s U).mp hU
  exact coefficient_domain_nhds C sign _

private theorem lastExpCutoff_mono (C : PacketCore Tag F n b) (p l : Fin m) (sign : Bool)
    {P P' : ℝ} (h : P ≤ P') {c : ℝ} (hc : c ∈ lastExpCutoffAtoms C p l sign P) :
    c ∈ lastExpCutoffAtoms C p l sign P' := by
  classical
  unfold lastExpCutoffAtoms at hc ⊢
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, Finset.mem_toList,
    Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iic, LeafSeries.mem_terms] at hc ⊢
  rcases hc with rfl | ⟨hc1, hc2⟩ | ⟨c', ⟨hs, hlt⟩, hat⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨hc1, hc2.trans h⟩)
  · exact Or.inr (Or.inr ⟨c', ⟨hs, hlt.trans_le h⟩, hat⟩)

private theorem lastExpCutItems_mono (C : PacketCore Tag F n b) (p l : Fin m)
    {s s' : TransitionRequest m} (hs : s.budget ≤ s'.budget) {U : Set (ComplexSpace n)}
    (hU : U ∈ lastExpCutItems C p l s) : U ∈ lastExpCutItems C p l s' := by
  unfold lastExpCutItems at hU ⊢
  obtain ⟨sign, hsign, hU⟩ := List.mem_flatMap.mp hU
  obtain ⟨c, hc, hU⟩ := List.mem_flatMap.mp hU
  refine List.mem_flatMap.mpr ⟨sign, hsign, List.mem_flatMap.mpr ⟨c, ?_, hU⟩⟩
  refine lastExpCutoff_mono C p l sign ?_ hc
  linarith [max_le_max (le_refl (0 : ℝ)) hs]

private theorem lastExpCutItems_nhds (C : PacketCore Tag F n b) (p l : Fin m)
    (s : TransitionRequest m) {U : Set (ComplexSpace n)} (hU : U ∈ lastExpCutItems C p l s) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold lastExpCutItems at hU
  obtain ⟨sign, -, hU⟩ := List.mem_flatMap.mp hU
  obtain ⟨c, -, hU⟩ := List.mem_flatMap.mp hU
  exact lastExpElem_nhds C p l sign c _ hU

private theorem lastExpBall_open (C : PacketCore Tag F n b) (p l : Fin m) (sb : Bool × ℝ) :
    IsOpen (lastExpBall C p l sb) := by
  unfold lastExpBall
  exact Metric.isOpen_ball

private theorem lastExpLeafDomain_open (C : PacketCore Tag F n b) (p : Fin m) (sign : Bool)
    (b₀ : ℝ) : IsOpen (lastExpLeafDomain C p sign b₀) := by
  unfold lastExpLeafDomain
  exact (C.coefficient sign
    ((PacketLabel.leaf m (lastLeaf p b₀)).terminalExponent rfl)).domain_open

private theorem lastExpElem_open (C : PacketCore Tag F n b) (p l : Fin m) (sign : Bool) (b₀ : ℝ)
    (e : PacketDomainUse m) {U : Set (ComplexSpace n)}
    (hU : U ∈ [lastExpBall C p l (sign, b₀), lastExpLeafDomain C p sign b₀] ++ C.useDomains e) :
    IsOpen U := by
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_cons.mp h with rfl | h
    · exact lastExpBall_open C p l _
    · rw [List.mem_singleton.mp h]
      exact lastExpLeafDomain_open C p sign b₀
  · exact C.useDomains_open e U h

private theorem lastExpCutItems_open (C : PacketCore Tag F n b) (p l : Fin m)
    (s : TransitionRequest m) {U : Set (ComplexSpace n)} (hU : U ∈ lastExpCutItems C p l s) :
    IsOpen U := by
  unfold lastExpCutItems at hU
  obtain ⟨sign, -, hU⟩ := List.mem_flatMap.mp hU
  obtain ⟨c, -, hU⟩ := List.mem_flatMap.mp hU
  exact lastExpElem_open C p l sign c _ hU

private theorem lastExpLabelItems_open (C : PacketCore Tag F n b) (p l : Fin m)
    (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)}
    (hU : U ∈ lastExpLabelItems C p l x) : IsOpen U := by
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hU
  exact lastExpBall_open C p l _

private theorem lastExpUseItems_open (C : PacketCore Tag F n b) (p l : Fin m)
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)}
    (hU : U ∈ lastExpUseItems C p l u) : IsOpen U := by
  obtain ⟨c, -, hU⟩ := List.mem_flatMap.mp hU
  exact lastExpElem_open C p l u.sign c _ hU

/- Sketch. Mirror the `_nhds` facts of the same lists in this file with `IsOpen`: coefficient
domains by `OrdinaryCoefficient.domain_open`, balls by `Metric.isOpen_ball`, base lists by
`ItemDomainLists.baseTransition_open`, `baseLabel_open`, `baseUse_open` and the `PacketCore`
openness laws (Blueprint/FlagCalculus/DemandItemFits.lean, PacketRealizations.lean).
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/
/-- Every listed domain is open. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
private theorem lastExpItems_open (C : PacketCore Tag F n b) (p l : Fin m) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)), U ∈ lastExpCutItems C p l t → IsOpen U) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)), U ∈ lastExpLabelItems C p l x → IsOpen U) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)), U ∈ lastExpUseItems C p l u → IsOpen U) :=
  ⟨fun t _ h => lastExpCutItems_open C p l t h,
    fun x _ h => lastExpLabelItems_open C p l x h,
    fun u _ h => lastExpUseItems_open C p l u h⟩

/-- The base lists of the last-band exponential demand. For a transition: the cut items of the
transition and of its deeper copy, the window and the base domains of the deeper copy. For a label
pair: the balls of its atoms. For a domain use: the balls of its atoms, the leaf coefficient
domains and base domains of its extra uses. -/
private def lastExpItems (C : PacketCore Tag F n b) (p l : Fin m) : ItemDomainLists m n b where
  transition := fun t =>
    lastExpCutItems C p l t ++ (lastExpCutItems C p l (deeperTransition t) ++
      (PacketRequest.transitionWindowDomains C (deeperTransition t) ++
        C.transitionDomains (deeperTransition t)))
  label := fun x => lastExpLabelItems C p l x
  use := fun u => lastExpUseItems C p l u
  transition_nhds := by
    intro t U hU
    rcases List.mem_append.mp hU with h | h
    · exact lastExpCutItems_nhds C p l _ h
    rcases List.mem_append.mp h with h | h
    · exact lastExpCutItems_nhds C p l _ h
    rcases List.mem_append.mp h with h | h
    · exact lastExpWindow_nhds C _ h
    · exact C.transitionDomains_nhds _ U h
  label_nhds := by
    intro x U hU
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hU
    exact lastExpBall_nhds C p l _
  use_nhds := by
    intro u U hU
    obtain ⟨c, -, hU⟩ := List.mem_flatMap.mp hU
    exact lastExpElem_nhds C p l u.sign c _ hU
  transition_open := fun t U hU => by
    simp only [List.mem_append] at hU
    rcases hU with h | h | h | h
    · exact (lastExpItems_open C p l).1 t U h
    · exact (lastExpItems_open C p l).1 _ U h
    · exact PacketRequest.transitionWindowDomains_open C _ U h
    · exact C.transitionDomains_open _ U h
  label_open := (lastExpItems_open C p l).2.1
  use_open := (lastExpItems_open C p l).2.2
  transition_budget := by
    intro t B U hB hU
    have hD : (deeperTransition t).budget ≤ (deeperTransition {t with budget := B}).budget := by
      show t.budget + 1 ≤ B + 1
      linarith
    change U ∈ lastExpCutItems C p l t ++ (lastExpCutItems C p l (deeperTransition t) ++
      (PacketRequest.transitionWindowDomains C (deeperTransition t) ++
        C.transitionDomains (deeperTransition t))) at hU
    change U ∈ lastExpCutItems C p l {t with budget := B} ++
      (lastExpCutItems C p l (deeperTransition {t with budget := B}) ++
      (PacketRequest.transitionWindowDomains C (deeperTransition {t with budget := B}) ++
        C.transitionDomains (deeperTransition {t with budget := B})))
    rcases List.mem_append.mp hU with h | h
    · exact List.mem_append_left _ (lastExpCutItems_mono C p l hB h)
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_right _ (List.mem_append_left _ (lastExpCutItems_mono C p l hD h))
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (windowDomains_mono C (deeperTransition t) (B := B + 1) (by
          show t.budget + 1 ≤ B + 1
          linarith) h)))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (C.transitionDomains_budget (deeperTransition t) (B + 1) U (by
          show t.budget + 1 ≤ B + 1
          linarith) h)))

private theorem mem_labelTerminalDomains_of (C : PacketCore Tag F n b) {x : Bool × PacketLabel m}
    (hx : x.2.1 = Fin.last m) :
    (C.coefficient x.1 (x.2.terminalExponent hx)).domain ∈
      PacketRequest.labelTerminalDomains C x := by
  unfold PacketRequest.labelTerminalDomains
  rw [dif_pos hx]
  exact List.mem_singleton_self _

private theorem lastExp_mem_baseLabel (C : PacketCore Tag F n b) (p l : Fin m)
    {x : Bool × PacketLabel m} {U : Set (ComplexSpace n)} (h : U ∈ lastExpLabelItems C p l x) :
    U ∈ ItemDomainLists.baseLabel C (lastExpItems C p l) x :=
  List.mem_append_right _ h

private theorem lastExp_mem_baseLabel_cdom (C : PacketCore Tag F n b) (p l : Fin m)
    {x : Bool × PacketLabel m} {U : Set (ComplexSpace n)} (h : U ∈ C.labelDomains x) :
    U ∈ ItemDomainLists.baseLabel C (lastExpItems C p l) x :=
  List.mem_append_left _ (List.mem_append_right _ h)

private theorem lastExp_mem_baseUse_items (C : PacketCore Tag F n b) (p l : Fin m)
    {u : PacketDomainUse m} {U : Set (ComplexSpace n)} (h : U ∈ lastExpUseItems C p l u) :
    U ∈ ItemDomainLists.baseUse C (lastExpItems C p l) u :=
  List.mem_append_right _ h

private theorem lastExp_mem_baseUse_cdom (C : PacketCore Tag F n b) (p l : Fin m)
    {u : PacketDomainUse m} {U : Set (ComplexSpace n)} (h : U ∈ C.useDomains u) :
    U ∈ ItemDomainLists.baseUse C (lastExpItems C p l) u :=
  List.mem_append_left _ (List.mem_append_right _ h)

private theorem lastExp_mem_baseTrans_window (C : PacketCore Tag F n b) (p l : Fin m)
    {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (h : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ ItemDomainLists.baseTransition C (lastExpItems C p l) t :=
  List.mem_append_left _ (List.mem_append_left _ h)

private theorem lastExp_mem_baseTrans_cdom (C : PacketCore Tag F n b) (p l : Fin m)
    {t : TransitionRequest m} {U : Set (ComplexSpace n)} (h : U ∈ C.transitionDomains t) :
    U ∈ ItemDomainLists.baseTransition C (lastExpItems C p l) t :=
  List.mem_append_left _ (List.mem_append_right _ h)

private theorem lastExp_mem_baseTrans_items (C : PacketCore Tag F n b) (p l : Fin m)
    {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (h : U ∈ (lastExpItems C p l).transition t) :
    U ∈ ItemDomainLists.baseTransition C (lastExpItems C p l) t :=
  List.mem_append_right _ h

private theorem lastExp_mem_transItems_cut (C : PacketCore Tag F n b) (p l : Fin m)
    {t : TransitionRequest m} {U : Set (ComplexSpace n)} (h : U ∈ lastExpCutItems C p l t) :
    U ∈ (lastExpItems C p l).transition t :=
  List.mem_append_left _ h

private theorem lastExp_mem_transItems_cutDeeper (C : PacketCore Tag F n b) (p l : Fin m)
    {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (h : U ∈ lastExpCutItems C p l (deeperTransition t)) :
    U ∈ (lastExpItems C p l).transition t :=
  List.mem_append_right _ (List.mem_append_left _ h)

private theorem lastExp_mem_transItems_deeperWindow (C : PacketCore Tag F n b) (p l : Fin m)
    {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (h : U ∈ PacketRequest.transitionWindowDomains C (deeperTransition t)) :
    U ∈ (lastExpItems C p l).transition t :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))

private theorem lastExp_mem_transItems_deeperCdom (C : PacketCore Tag F n b) (p l : Fin m)
    {t : TransitionRequest m} {U : Set (ComplexSpace n)}
    (h : U ∈ C.transitionDomains (deeperTransition t)) :
    U ∈ (lastExpItems C p l).transition t :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))

private theorem lastExp_mem_cutItems (C : PacketCore Tag F n b) (p l : Fin m)
    {t : TransitionRequest m} {s : Bool} {c : ℝ} {U : Set (ComplexSpace n)}
    (hc : c ∈ lastExpCutoffAtoms C p l s (max 0 t.budget + 1))
    (hU : U ∈ lastExpCutElem C p l s c) : U ∈ lastExpCutItems C p l t := by
  unfold lastExpCutItems
  refine List.mem_flatMap.mpr ⟨s, ?_, List.mem_flatMap.mpr ⟨c, hc, hU⟩⟩
  cases s <;> simp

private theorem lastExp_cutElem_ball (C : PacketCore Tag F n b) (p l : Fin m) (s : Bool) (c : ℝ) :
    lastExpBall C p l (s, c) ∈ lastExpCutElem C p l s c := by
  unfold lastExpCutElem
  simp

private theorem lastExp_cutElem_leaf (C : PacketCore Tag F n b) (p l : Fin m) (s : Bool) (c : ℝ) :
    lastExpLeafDomain C p s c ∈ lastExpCutElem C p l s c := by
  unfold lastExpCutElem
  simp

private theorem lastExp_cutElem_use (C : PacketCore Tag F n b) (p l : Fin m) (s : Bool) (c : ℝ)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ C.useDomains (lastExpLeafUse p l s c p PacketRegion.fringe)) :
    U ∈ lastExpCutElem C p l s c := by
  unfold lastExpCutElem
  exact List.mem_append_right _ hU

private theorem lastExp_labelItems_ball (C : PacketCore Tag F n b) (p l : Fin m)
    {x : Bool × PacketLabel m} {c : ℝ} (hc : c ∈ lastExpLabelAtoms C p l x) :
    lastExpBall C p l (x.1, c) ∈ lastExpLabelItems C p l x :=
  List.mem_map.mpr ⟨c, hc, rfl⟩

private theorem lastExp_useItems_ball (C : PacketCore Tag F n b) (p l : Fin m)
    {u : PacketDomainUse m} {c : ℝ} (hc : c ∈ lastExpUseAtoms C p l u) :
    lastExpBall C p l (u.sign, c) ∈ lastExpUseItems C p l u := by
  unfold lastExpUseItems
  refine List.mem_flatMap.mpr ⟨c, hc, ?_⟩
  simp

private theorem lastExp_useItems_leaf (C : PacketCore Tag F n b) (p l : Fin m)
    {u : PacketDomainUse m} {c : ℝ} (hc : c ∈ lastExpUseAtoms C p l u) :
    lastExpLeafDomain C p u.sign c ∈ lastExpUseItems C p l u := by
  unfold lastExpUseItems
  refine List.mem_flatMap.mpr ⟨c, hc, ?_⟩
  simp

private theorem lastExp_useItems_cdom (C : PacketCore Tag F n b) (p l : Fin m)
    {u : PacketDomainUse m} {c : ℝ} {U : Set (ComplexSpace n)} (hc : c ∈ lastExpUseAtoms C p l u)
    (hU : U ∈ C.useDomains (lastExpLeafUse p l u.sign c u.owner u.region)) :
    U ∈ lastExpUseItems C p l u := by
  unfold lastExpUseItems
  refine List.mem_flatMap.mpr ⟨c, hc, ?_⟩
  exact List.mem_append_right _ hU

private theorem lastExp_atom_label (C : PacketCore Tag F n b) (p l : Fin m)
    {R : PacketRequest m n k b} {x : Bool × PacketLabel m} (hx : x ∈ R.labels)
    {s : Bool} {c : ℝ} (hs : s = x.1) (hc : c ∈ lastExpLabelAtoms C p l x) :
    (s, c) ∈ lastExpAtoms C p l R := by
  unfold lastExpAtoms
  refine List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hx, ?_⟩))
  exact List.mem_map.mpr ⟨c, hc, by rw [hs]⟩

private theorem lastExp_atom_use (C : PacketCore Tag F n b) (p l : Fin m)
    {R : PacketRequest m n k b} {u : PacketDomainUse m} (hu : u ∈ R.domainUses)
    {s : Bool} {c : ℝ} (hs : s = u.sign) (hc : c ∈ lastExpUseAtoms C p l u) :
    (s, c) ∈ lastExpAtoms C p l R := by
  unfold lastExpAtoms
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, ?_⟩))
  exact List.mem_map.mpr ⟨c, hc, by rw [hs]⟩

private theorem lastExp_atom_trans (C : PacketCore Tag F n b) (p l : Fin m)
    {R : PacketRequest m n k b} {t : TransitionRequest m}
    (ht : t ∈ R.transitions ++ R.transitions.map deeperTransition) {s : Bool} {c : ℝ}
    (hc : c ∈ lastExpCutoffAtoms C p l s (max 0 t.budget + 1)) :
    (s, c) ∈ lastExpAtoms C p l R := by
  unfold lastExpAtoms
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
  refine List.mem_flatMap.mpr ⟨s, ?_, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
  cases s <;> simp

/-- Every atom of the demand comes from a label pair, a domain use, or a transition (and its
deeper copy). -/
private theorem lastExpAtoms_cases (C : PacketCore Tag F n b) (p l : Fin m)
    {R : PacketRequest m n k b} {s : Bool} {c : ℝ} (h : (s, c) ∈ lastExpAtoms C p l R) :
    (∃ x ∈ R.labels, s = x.1 ∧ c ∈ lastExpLabelAtoms C p l x) ∨
    (∃ u ∈ R.domainUses, s = u.sign ∧ c ∈ lastExpUseAtoms C p l u) ∨
    (∃ t ∈ R.transitions, c ∈ lastExpCutoffAtoms C p l s (max 0 t.budget + 1)) ∨
    (∃ t ∈ R.transitions, c ∈ lastExpCutoffAtoms C p l s (max 0 (deeperTransition t).budget + 1)) := by
  unfold lastExpAtoms at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Prod.mk.injEq] at h
  rcases h with (⟨x, hx, c', hc', rfl, rfl⟩ | ⟨u, hu, c', hc', rfl, rfl⟩) |
    ⟨t, ht, sign, -, c', hc', rfl, rfl⟩
  · exact Or.inl ⟨x, hx, rfl, hc'⟩
  · exact Or.inr (Or.inl ⟨u, hu, rfl, hc'⟩)
  · rcases ht with ht | ⟨t₀, ht₀, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨t, ht, hc'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t₀, ht₀, hc'⟩))

private theorem lastExp_extra_use (C : PacketCore Tag F n b) (p l : Fin m)
    {L : PacketRequest m n k b} {u : PacketDomainUse m} (hu : u ∈ L.domainUses)
    (hnone : u.backgroundNode = none) {c : ℝ} (hc : c ∈ lastExpUseAtoms C p l u) :
    lastExpLeafUse p l u.sign c u.owner u.region ∈ (lastExpDemand C p l L).domainUses := by
  change _ ∈ L.domainUses ++ lastExpExtraUses C p l L
  refine List.mem_append_right _ ?_
  unfold lastExpExtraUses
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨u, List.mem_filter.mpr ⟨hu, by simp [hnone]⟩, ?_⟩
  exact List.mem_map.mpr ⟨c, hc, rfl⟩

private theorem lastExp_extra_trans (C : PacketCore Tag F n b) (p l : Fin m)
    {L : PacketRequest m n k b} {t : TransitionRequest m}
    (ht : t ∈ L.transitions ++ L.transitions.map deeperTransition) {s : Bool} {c : ℝ}
    (hc : c ∈ lastExpCutoffAtoms C p l s (max 0 t.budget + 1)) :
    lastExpLeafUse p l s c p PacketRegion.fringe ∈ (lastExpDemand C p l L).domainUses := by
  change _ ∈ L.domainUses ++ lastExpExtraUses C p l L
  refine List.mem_append_right _ ?_
  unfold lastExpExtraUses
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
  refine List.mem_flatMap.mpr ⟨s, ?_, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
  cases s <;> simp

/-- The extra uses of the demand: each comes from a use of the request, or from a transition
(and its deeper copy) of the request, and the generating item is new when the extra use is. -/
private theorem lastExpUses_cases (C : PacketCore Tag F n b) (p l : Fin m)
    {L R : PacketRequest m n k b} {u : PacketDomainUse m}
    (hu : u ∈ (lastExpDemand C p l R).domainUses)
    (hnot : u ∉ (lastExpDemand C p l L).domainUses) :
    (u ∈ R.domainUses ∧ u ∉ L.domainUses) ∨
    (∃ u' ∈ R.domainUses, u'.backgroundNode = none ∧ u' ∉ L.domainUses ∧
      ∃ c ∈ lastExpUseAtoms C p l u', u = lastExpLeafUse p l u'.sign c u'.owner u'.region) ∨
    (∃ t₀ ∈ R.transitions, t₀ ∉ L.transitions ∧ ∃ (sign : Bool) (c : ℝ),
      u = lastExpLeafUse p l sign c p PacketRegion.fringe ∧
      (c ∈ lastExpCutoffAtoms C p l sign (max 0 t₀.budget + 1) ∨
        c ∈ lastExpCutoffAtoms C p l sign (max 0 (deeperTransition t₀).budget + 1))) := by
  change u ∈ R.domainUses ++ lastExpExtraUses C p l R at hu
  change u ∉ L.domainUses ++ lastExpExtraUses C p l L at hnot
  rcases List.mem_append.mp hu with hu | hu
  · exact Or.inl ⟨hu, fun hL => hnot (List.mem_append_left _ hL)⟩
  unfold lastExpExtraUses at hu
  rcases List.mem_append.mp hu with hbf | ht
  · rcases List.mem_append.mp hbf with hb | hf
    · exact absurd (List.mem_append_right _ (by
        unfold lastExpExtraUses
        exact List.mem_append_left _ (List.mem_append_left _ hb))) hnot
    · obtain ⟨u', hu'mem, hu'⟩ := List.mem_flatMap.mp hf
      obtain ⟨hu'R, hdec⟩ := List.mem_filter.mp hu'mem
      have hnone : u'.backgroundNode = none := by simpa using hdec
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu'
      by_cases hL : u' ∈ L.domainUses
      · exact absurd (lastExp_extra_use C p l hL hnone hc) hnot
      · exact Or.inr (Or.inl ⟨u', hu'R, hnone, hL, c, hc, rfl⟩)
  · obtain ⟨t, htm, hut⟩ := List.mem_flatMap.mp ht
    obtain ⟨sign, -, hus⟩ := List.mem_flatMap.mp hut
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hus
    rcases List.mem_append.mp htm with htR | htD
    · by_cases htL : t ∈ L.transitions
      · exact absurd (lastExp_extra_trans C p l (List.mem_append_left _ htL) hc) hnot
      · exact Or.inr (Or.inr ⟨t, htR, htL, sign, c, rfl, Or.inl hc⟩)
    · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp htD
      by_cases htL : t₀ ∈ L.transitions
      · exact absurd (lastExp_extra_trans C p l
          (List.mem_append_right _ (List.mem_map.mpr ⟨t₀, htL, rfl⟩)) hc) hnot
      · exact Or.inr (Or.inr ⟨t₀, ht₀, htL, sign, c, rfl, Or.inr hc⟩)

private theorem lastExpTrans_cases (C : PacketCore Tag F n b) (p l : Fin m)
    {L R : PacketRequest m n k b} {t : TransitionRequest m}
    (ht : t ∈ (lastExpDemand C p l R).transitions)
    (hnot : t ∉ (lastExpDemand C p l L).transitions) :
    (t ∈ R.transitions ∧ t ∉ L.transitions) ∨
      ∃ t₀ ∈ R.transitions, t₀ ∉ L.transitions ∧ t = deeperTransition t₀ := by
  change t ∈ R.transitions ++ R.transitions.map deeperTransition at ht
  change t ∉ L.transitions ++ L.transitions.map deeperTransition at hnot
  rcases List.mem_append.mp ht with ht | ht
  · exact Or.inl ⟨ht, fun h => hnot (List.mem_append_left _ h)⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact Or.inr ⟨t₀, ht₀, fun h => hnot
      (List.mem_append_right _ (List.mem_map.mpr ⟨t₀, h, rfl⟩)), rfl⟩

private theorem foldr_min_attained (l : List ℝ) (z : ℝ) :
    l.foldr min z = z ∨ ∃ a ∈ l, l.foldr min z = a := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases min_choice a (l.foldr min z) with h | h
    · exact Or.inr ⟨a, List.mem_cons_self, h⟩
    · rcases ih with ih | ⟨a', ha', he⟩
      · exact Or.inl (h.trans ih)
      · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h.trans he⟩

/-- A smaller last-band radius is the radius of an atom of the later request that the earlier one
lacks. -/
private theorem lastExp_exists_new_atom (C : PacketCore Tag F n b) (p l : Fin m)
    {L R : PacketRequest m n k b} (hρ : lastExpRadius C p l R < lastExpRadius C p l L) :
    ∃ sb : Bool × ℝ, sb ∈ lastExpAtoms C p l R ∧ atomRadius C p l sb = lastExpRadius C p l R ∧
      sb ∉ lastExpAtoms C p l L := by
  rcases foldr_min_attained ((lastExpAtoms C p l R).map (atomRadius C p l)) 1 with h1 | ⟨a, ha, h2⟩
  · exfalso
    have h1' : lastExpRadius C p l R = 1 := h1
    linarith [lastExpRadius_le_one C p l L]
  · obtain ⟨sb, hsb, rfl⟩ := List.mem_map.mp ha
    refine ⟨sb, hsb, h2.symm, fun hL => ?_⟩
    have h3 := lastExpRadius_le_of_mem C p l L hL
    have h4 : lastExpRadius C p l R = atomRadius C p l sb := h2
    linarith

/-- A new atom of the later request gives a new base domain: its ball. -/
private theorem lastExp_newAtom_nbd (C : PacketCore Tag F n b) (p l : Fin m)
    {L R : PacketRequest m n k b} {sb : Bool × ℝ} (hR : sb ∈ lastExpAtoms C p l R)
    (hL : sb ∉ lastExpAtoms C p l L) :
    PacketRequest.NewBaseItemDomain C (lastExpItems C p l) L R (lastExpBall C p l sb) := by
  obtain ⟨s, c⟩ := sb
  rcases lastExpAtoms_cases C p l hR with
    ⟨x, hx, hs, hc⟩ | ⟨u, hu, hs, hc⟩ | ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
  · have hxL : x ∉ L.labels := fun h => hL (lastExp_atom_label C p l h hs hc)
    subst hs
    exact Or.inr (Or.inl ⟨x, hx, hxL, lastExp_mem_baseLabel C p l (lastExp_labelItems_ball C p l hc)⟩)
  · by_cases huL : u ∈ L.domainUses
    · exact absurd (lastExp_atom_use C p l huL hs hc) hL
    · subst hs
      exact Or.inr (Or.inr ⟨u, hu, huL, lastExp_mem_baseUse_items C p l
        (lastExp_useItems_ball C p l hc)⟩)
  · by_cases htL : t ∈ L.transitions
    · exact absurd (lastExp_atom_trans C p l (List.mem_append_left _ htL) hc) hL
    · exact Or.inl ⟨t, ht, htL, lastExp_mem_baseTrans_items C p l
        (lastExp_mem_transItems_cut C p l (lastExp_mem_cutItems C p l hc
          (lastExp_cutElem_ball C p l s c)))⟩
  · by_cases htL : t ∈ L.transitions
    · exact absurd (lastExp_atom_trans C p l
        (List.mem_append_right _ (List.mem_map.mpr ⟨t, htL, rfl⟩)) hc) hL
    · exact Or.inl ⟨t, ht, htL, lastExp_mem_baseTrans_items C p l
        (lastExp_mem_transItems_cutDeeper C p l (lastExp_mem_cutItems C p l hc
          (lastExp_cutElem_ball C p l s c)))⟩

/-- Part 1 of the fit: the terminal coefficient domain of a label that the later demand may use
beyond the earlier one is a base domain of an item the later request adds. -/
private theorem lastExp_newLabel_base (C : PacketCore Tag F n b) (p l : Fin m)
    {L R : PacketRequest m n k b} (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
    (hnl : PacketRequest.NewLabel C (lastExpDemand C p l L) (lastExpDemand C p l R) sign α) :
    PacketRequest.NewBaseItemDomain C (lastExpItems C p l) L R
      (C.coefficient sign (α.terminalExponent hα)).domain := by
  unfold PacketRequest.NewLabel at hnl
  rcases hnl with ⟨hx, hxn⟩ | ⟨u, hu, hun, hus, hul⟩ | ⟨t, ht, hnot, a, ha, hcase⟩
  · simp only [lastExpDemand, Finset.mem_union] at hx hxn
    rcases hx with hx | hx
    · have hxL : (sign, α) ∉ L.labels := fun h => hxn (Or.inl h)
      exact Or.inr (Or.inl ⟨(sign, α), hx, hxL,
        List.mem_append_left _ (List.mem_append_left _ (mem_labelTerminalDomains_of C hα))⟩)
    · exact absurd (Or.inr hx) hxn
  · rcases lastExpUses_cases C p l hu hun with
      ⟨hu', hL'⟩ | ⟨u', hu', -, hL', c, hc, rfl⟩ | ⟨t₀, ht₀, hL₀, sign', c, rfl, hb⟩
    · subst hus
      subst hul
      exact Or.inr (Or.inr ⟨u, hu', hL',
        List.mem_append_left _ (List.mem_append_left _ (mem_labelTerminalDomains_of C hα))⟩)
    · subst hus
      subst hul
      exact Or.inr (Or.inr ⟨u', hu', hL', lastExp_mem_baseUse_items C p l
        (lastExp_useItems_leaf C p l hc)⟩)
    · subst hus
      subst hul
      rcases hb with hb | hb
      · exact Or.inl ⟨t₀, ht₀, hL₀, lastExp_mem_baseTrans_items C p l
          (lastExp_mem_transItems_cut C p l (lastExp_mem_cutItems C p l hb
            (lastExp_cutElem_leaf C p l sign' c)))⟩
      · exact Or.inl ⟨t₀, ht₀, hL₀, lastExp_mem_baseTrans_items C p l
          (lastExp_mem_transItems_cutDeeper C p l (lastExp_mem_cutItems C p l hb
            (lastExp_cutElem_leaf C p l sign' c)))⟩
  · have hU : (C.coefficient sign (α.terminalExponent hα)).domain ∈
        PacketRequest.transitionWindowDomains C t :=
      (mem_transitionWindowDomains_iff C t _).mpr ⟨sign, α, hα, a, ha, hcase, rfl⟩
    rcases lastExpTrans_cases C p l ht hnot with ⟨ht', hL'⟩ | ⟨t₀, ht₀, hL₀, rfl⟩
    · exact Or.inl ⟨t, ht', hL', lastExp_mem_baseTrans_window C p l hU⟩
    · exact Or.inl ⟨t₀, ht₀, hL₀, lastExp_mem_baseTrans_items C p l
        (lastExp_mem_transItems_deeperWindow C p l hU)⟩

/-- Part 3 of the fit: a base domain of an item the later demand adds is a base domain of an item
the later request adds. -/
private theorem lastExp_newItem_base (C : PacketCore Tag F n b) (p l : Fin m)
    {L R : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (hU : PacketRequest.NewItemDomain C (lastExpDemand C p l L) (lastExpDemand C p l R) U) :
    PacketRequest.NewBaseItemDomain C (lastExpItems C p l) L R U := by
  unfold PacketRequest.NewItemDomain at hU
  rcases hU with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩
  · rcases lastExpTrans_cases C p l ht hnot with ⟨ht', hL'⟩ | ⟨t₀, ht₀, hL₀, rfl⟩
    · exact Or.inl ⟨t, ht', hL', lastExp_mem_baseTrans_cdom C p l hU⟩
    · exact Or.inl ⟨t₀, ht₀, hL₀, lastExp_mem_baseTrans_items C p l
        (lastExp_mem_transItems_deeperCdom C p l hU)⟩
  · simp only [lastExpDemand, Finset.mem_union] at hx hnot
    rcases hx with hx | hx
    · have hxL : x ∉ L.labels := fun h => hnot (Or.inl h)
      exact Or.inr (Or.inl ⟨x, hx, hxL, lastExp_mem_baseLabel_cdom C p l hU⟩)
    · exact absurd (Or.inr hx) hnot
  · rcases lastExpUses_cases C p l hu hnot with
      ⟨hu', hL'⟩ | ⟨u', hu', -, hL', c, hc, rfl⟩ | ⟨t₀, ht₀, hL₀, sign, c, rfl, hb⟩
    · exact Or.inr (Or.inr ⟨u, hu', hL', lastExp_mem_baseUse_cdom C p l hU⟩)
    · exact Or.inr (Or.inr ⟨u', hu', hL', lastExp_mem_baseUse_items C p l
        (lastExp_useItems_cdom C p l hc hU)⟩)
    · rcases hb with hb | hb
      · exact Or.inl ⟨t₀, ht₀, hL₀, lastExp_mem_baseTrans_items C p l
          (lastExp_mem_transItems_cut C p l (lastExp_mem_cutItems C p l hb
            (lastExp_cutElem_use C p l sign c hU)))⟩
      · exact Or.inl ⟨t₀, ht₀, hL₀, lastExp_mem_baseTrans_items C p l
          (lastExp_mem_transItems_cutDeeper C p l (lastExp_mem_cutItems C p l hb
            (lastExp_cutElem_use C p l sign c hU)))⟩

/-- Part 4 of the fit: the two room cuts are idle on the rooms that the balls of the new base
items contain. -/
private theorem lastExp_room_fit (C : PacketCore Tag F n b) (p l : Fin m)
    {L R : PacketRequest m n k b} (h : L.Refines R) (V W : Set (ComplexSpace n))
    (hV : V ⊆ R.ordinary.larger) (hW : W ⊆ R.ordinary.smaller) (hWV : W ⊆ V)
    (hH : ∀ U : Set (ComplexSpace n),
      PacketRequest.NewBaseItemDomain C (lastExpItems C p l) L R U → closure V ⊆ U) :
    (lastExpDemand C p l L).ordinary.larger ∩ V ⊆ (lastExpDemand C p l R).ordinary.larger ∧
      (lastExpDemand C p l L).ordinary.smaller ∩ W ⊆
        (lastExpDemand C p l R).ordinary.smaller := by
  have hρpos := lastExpRadius_pos C p l R
  rcases (lastExpRadius_le_of_refines C p l h).lt_or_eq with hlt | heq
  · obtain ⟨sb, hsbR, hsbeq, hsbL⟩ := lastExp_exists_new_atom C p l hlt
    have hball : closure V ⊆ lastExpBall C p l sb :=
      hH _ (lastExp_newAtom_nbd C p l hsbR hsbL)
    have hVball : V ⊆ Metric.ball (germPoint b) (lastExpRadius C p l R) := by
      intro z hz
      have hz' := hball (subset_closure hz)
      unfold lastExpBall at hz'
      rw [hsbeq] at hz'
      exact hz'
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨-, hzV⟩ := hz
      show z ∈ R.ordinary.larger ∩ Metric.ball (germPoint b) (2 * lastExpRadius C p l R)
      exact ⟨hV hzV, Metric.ball_subset_ball (by linarith) (hVball hzV)⟩
    · obtain ⟨-, hzW⟩ := hz
      show z ∈ R.ordinary.smaller ∩ Metric.ball (germPoint b) (lastExpRadius C p l R)
      exact ⟨hW hzW, hVball (hWV hzW)⟩
  · refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨hzP, hzV⟩ := hz
      have hzP' : z ∈ L.ordinary.larger ∩
          Metric.ball (germPoint b) (2 * lastExpRadius C p l L) := hzP
      show z ∈ R.ordinary.larger ∩ Metric.ball (germPoint b) (2 * lastExpRadius C p l R)
      exact ⟨hV hzV, by rw [heq]; exact hzP'.2⟩
    · obtain ⟨hzP, hzW⟩ := hz
      have hzP' : z ∈ L.ordinary.smaller ∩
          Metric.ball (germPoint b) (lastExpRadius C p l L) := hzP
      show z ∈ R.ordinary.smaller ∩ Metric.ball (germPoint b) (lastExpRadius C p l R)
      exact ⟨hW hzW, by rw [heq]; exact hzP'.2⟩

/-- The demand of the last-band exponential tail fits item by item on lists chosen once.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
private theorem lastExpDemand_itemFits (C : PacketCore Tag F n b) (p l : Fin m) :
    ∃ X : ItemDomainLists m n b, ∀ L R : PacketRequest m n k b, L.Refines R →
      DemandItemFits C X L R (lastExpDemand C p l L) (lastExpDemand C p l R) := by
  refine ⟨lastExpItems C p l, fun L R h => ?_⟩
  unfold DemandItemFits
  exact ⟨fun sign α hα hnl => lastExp_newLabel_base C p l sign α hα hnl,
    fun U hU _ hUR => absurd hU hUR,
    fun U hU => lastExp_newItem_base C p l hU,
    fun V W hV hW hWV hH => lastExp_room_fit C p l h V W hV hW hWV hH⟩

/-- The atoms of the two root labels of the last band, paired with their sign. -/
private def lastExpRootAtoms (C : PacketCore Tag F n b) (p l : Fin m) : List (Bool × ℝ) :=
  [true, false].flatMap (fun sign =>
    (((lastExpSeries C p l sign).coef (labelLeafCoord p ⟨p.castSucc, 0⟩)).atoms.map
      (fun b₀ => (sign, b₀))))

private theorem mem_lastExpRootAtoms (C : PacketCore Tag F n b) (p l : Fin m) {s : Bool} {c : ℝ}
    (hc : c ∈ ((lastExpSeries C p l s).coef (labelLeafCoord p ⟨p.castSucc, 0⟩)).atoms) :
    (s, c) ∈ lastExpRootAtoms C p l := by
  unfold lastExpRootAtoms
  exact List.mem_flatMap.mpr ⟨s, by cases s <;> simp, List.mem_map.mpr ⟨c, hc, rfl⟩⟩

/-- The least radius of the root atoms, capped at one. -/
private def lastExpRootRadius (C : PacketCore Tag F n b) (p l : Fin m) : ℝ :=
  ((lastExpRootAtoms C p l).map (atomRadius C p l)).foldr min 1

private theorem lastExpRootRadius_pos (C : PacketCore Tag F n b) (p l : Fin m) :
    0 < lastExpRootRadius C p l := by
  unfold lastExpRootRadius
  refine foldr_min_pos one_pos ?_
  intro a ha
  obtain ⟨sb, _, rfl⟩ := List.mem_map.mp ha
  exact atomRadius_pos C p l sb

private theorem mem_rootPair_last (p : Fin m) {x : Bool × PacketLabel m}
    (hx : x ∈ PacketRequest.rootPair p 0) :
    x = (true, ⟨p.castSucc, 0⟩) ∨ x = (false, ⟨p.castSucc, 0⟩) := by
  unfold PacketRequest.rootPair at hx
  simpa using hx

private theorem lastExpAtoms_item_free_mem (C : PacketCore Tag F n b) (p l : Fin m)
    {E : PacketRequest m n k b} (hlab : E.labels ⊆ PacketRequest.rootPair p 0)
    (hdu : E.domainUses = []) (htr : E.transitions = []) :
    ∀ sb ∈ lastExpAtoms C p l E, sb ∈ lastExpRootAtoms C p l := by
  rintro ⟨sign, b₀⟩ hsb
  unfold lastExpAtoms at hsb
  simp only [hdu, htr, List.flatMap_nil, List.map_nil, List.append_nil] at hsb
  obtain ⟨x, hx, hb⟩ := List.mem_flatMap.mp hsb
  obtain ⟨c, hc, hcb⟩ := List.mem_map.mp hb
  rcases mem_rootPair_last p (hlab (Finset.mem_toList.mp hx)) with rfl | rfl
  · rw [← hcb]
    exact mem_lastExpRootAtoms C p l hc
  · rw [← hcb]
    exact mem_lastExpRootAtoms C p l hc

private theorem lastExpRootRadius_le_item_free (C : PacketCore Tag F n b) (p l : Fin m)
    {E : PacketRequest m n k b} (hlab : E.labels ⊆ PacketRequest.rootPair p 0)
    (hdu : E.domainUses = []) (htr : E.transitions = []) :
    lastExpRootRadius C p l ≤ lastExpRadius C p l E := by
  unfold lastExpRootRadius lastExpRadius
  refine le_foldr_min (foldr_min_le_init _ _) ?_
  intro a ha
  obtain ⟨sb, hsb, rfl⟩ := List.mem_map.mp ha
  exact foldr_min_le_of_mem
    (List.mem_map.mpr ⟨sb, lastExpAtoms_item_free_mem C p l hlab hdu htr sb hsb, rfl⟩)

/-- The fixed ordinary domains of the floor: the ball of the root radius at the germ point, and
the base domains of the two root labels and of the two band uses of the last band. -/
private def lastExpFloorDomains (C : PacketCore Tag F n b) (p l : Fin m) :
    List (Set (ComplexSpace n)) :=
  [Metric.ball (germPoint b) (lastExpRootRadius C p l)] ++
    C.labelDomains (true, ⟨p.castSucc, 0⟩) ++ C.labelDomains (false, ⟨p.castSucc, 0⟩) ++
    C.useDomains (⟨true, ⟨p.castSucc, 0⟩, some l, p, .band⟩ : PacketDomainUse m) ++
    C.useDomains (⟨false, ⟨p.castSucc, 0⟩, some l, p, .band⟩ : PacketDomainUse m)

private theorem lastExpFloorDomains_nhds (C : PacketCore Tag F n b) (p l : Fin m) :
    ∀ U ∈ lastExpFloorDomains C p l, U ∈ nhds (fun j => (b j : ℂ)) := by
  intro U hU
  unfold lastExpFloorDomains at hU
  simp only [List.mem_append, List.mem_singleton] at hU
  rcases hU with (((hU | hU) | hU) | hU) | hU
  · subst hU
    exact Metric.ball_mem_nhds _ (lastExpRootRadius_pos C p l)
  · exact C.labelDomains_nhds _ U hU
  · exact C.labelDomains_nhds _ U hU
  · exact C.useDomains_nhds _ U hU
  · exact C.useDomains_nhds _ U hU

private theorem lastExpFloorDomains_ball (C : PacketCore Tag F n b) (p l : Fin m) :
    Metric.ball (germPoint b) (lastExpRootRadius C p l) ∈ lastExpFloorDomains C p l := by
  simp [lastExpFloorDomains]

private theorem lastExpExtraUses_item_free (C : PacketCore Tag F n b) (p l : Fin m)
    {E : PacketRequest m n k b} (hdu : E.domainUses = []) (htr : E.transitions = []) :
    lastExpExtraUses C p l E =
      [(⟨true, ⟨p.castSucc, 0⟩, some l, p, .band⟩ : PacketDomainUse m),
        (⟨false, ⟨p.castSucc, 0⟩, some l, p, .band⟩ : PacketDomainUse m)] := by
  unfold lastExpExtraUses
  simp [hdu, htr]

/- Proof sketch. `lastExpDemand C p l E` for an item-free `E` (roots `⟨p, 0⟩`) adds
the items it generates from the two roots, the same for every item-free `E` (the generators used in
`lastExpDemand_itemFits` at the roots); their base domains on `C`, and the balls of any cut at those
fixed labels, form one fixed list. Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
/-- The last-band exponential demand of an item-free request adds only domains of one fixed list. -/
private theorem lastExpDemand_floor (C : PacketCore Tag F n b) (p l : Fin m) :
    ∃ Lst : List (Set (ComplexSpace n)), (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ E : PacketRequest m n k b, E.ItemFree (PacketRequest.rootPair p 0) →
        DemandFloor C Lst E (lastExpDemand C p l E) := by
  refine ⟨lastExpFloorDomains C p l, lastExpFloorDomains_nhds C p l, ?_, ?_⟩
  · intro U hU
    unfold lastExpFloorDomains at hU
    simp only [List.mem_append, List.mem_singleton] at hU
    rcases hU with (((hU | hU) | hU) | hU) | hU
    · subst hU
      exact Metric.isOpen_ball
    · exact C.labelDomains_open _ U hU
    · exact C.labelDomains_open _ U hU
    · exact C.useDomains_open _ U hU
    · exact C.useDomains_open _ U hU
  intro E hE
  obtain ⟨hlab, hdu, htr, hreq⟩ := hE
  have hEU := lastExpExtraUses_item_free C p l hdu htr
  have hPtr : (lastExpDemand C p l E).transitions = [] := by
    change E.transitions ++ E.transitions.map deeperTransition = []
    simp [htr]
  have hmemL : ∀ x ∈ (lastExpDemand C p l E).labels,
      x ∈ E.labels ∨ x = (true, ⟨p.castSucc, 0⟩) ∨ x = (false, ⟨p.castSucc, 0⟩) := by
    intro x hx
    change x ∈ E.labels ∪ _ at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Or.inl h
    · rcases Finset.mem_insert.mp h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp h'))
  have hmemU : ∀ u ∈ (lastExpDemand C p l E).domainUses,
      u = (⟨true, ⟨p.castSucc, 0⟩, some l, p, .band⟩ : PacketDomainUse m) ∨
        u = (⟨false, ⟨p.castSucc, 0⟩, some l, p, .band⟩ : PacketDomainUse m) := by
    intro u hu
    change u ∈ E.domainUses ++ lastExpExtraUses C p l E at hu
    rw [hdu, List.nil_append, hEU] at hu
    simpa using hu
  have hLt : ∀ U, U ∈ C.labelDomains (true, ⟨p.castSucc, 0⟩) →
      U ∈ lastExpFloorDomains C p l := fun U h => by simp [lastExpFloorDomains, h]
  have hLf : ∀ U, U ∈ C.labelDomains (false, ⟨p.castSucc, 0⟩) →
      U ∈ lastExpFloorDomains C p l := fun U h => by simp [lastExpFloorDomains, h]
  have hUt : ∀ U, U ∈ C.useDomains (⟨true, ⟨p.castSucc, 0⟩, some l, p, .band⟩ :
      PacketDomainUse m) → U ∈ lastExpFloorDomains C p l :=
    fun U h => by simp [lastExpFloorDomains, h]
  have hUf : ∀ U, U ∈ C.useDomains (⟨false, ⟨p.castSucc, 0⟩, some l, p, .band⟩ :
      PacketDomainUse m) → U ∈ lastExpFloorDomains C p l :=
    fun U h => by simp [lastExpFloorDomains, h]
  have hr0 := lastExpRootRadius_le_item_free C p l hlab hdu htr
  have hrE := lastExpRadius_pos C p l E
  unfold DemandFloor
  refine ⟨fun sign α hα hNL => ?_, fun U hU _ => ?_, fun U hU => ?_, fun V W hV hW hWV hcl => ?_⟩
  · have key : α.1 = p.castSucc := by
      rcases hNL with ⟨hmem, hnot⟩ | ⟨u, hu, -, -, hul⟩ | ⟨t, ht, -⟩
      · rcases hmemL _ hmem with h | h | h
        · exact absurd h hnot
        · exact congrArg (fun x : Bool × PacketLabel m => x.2.1) h
        · exact congrArg (fun x : Bool × PacketLabel m => x.2.1) h
      · rcases hmemU u hu with rfl | rfl
        · exact congrArg (fun a : PacketLabel m => a.1) hul.symm
        · exact congrArg (fun a : PacketLabel m => a.1) hul.symm
      · simp [hPtr] at ht
    exact absurd (key.symm.trans hα) (Fin.castSucc_lt_last p).ne
  · have hU' : U ∈ E.ordinaryDomainRequirements := hU
    rw [hreq] at hU'
    simp at hU'
  · rcases hU with ⟨t, ht, -, -⟩ | ⟨x, hx, hxE, hUx⟩ | ⟨u, hu, -, hUu⟩
    · simp [hPtr] at ht
    · rcases hmemL x hx with h | rfl | rfl
      · exact absurd h hxE
      · exact hLt U hUx
      · exact hLf U hUx
    · rcases hmemU u hu with rfl | rfl
      · exact hUt U hUu
      · exact hUf U hUu
  · have hVb : V ⊆ Metric.ball (germPoint b) (lastExpRootRadius C p l) :=
      (subset_closure : V ⊆ closure V).trans (hcl _ (lastExpFloorDomains_ball C p l))
    refine ⟨?_, ?_⟩
    · show V ⊆ E.ordinary.larger ∩ Metric.ball (germPoint b) (2 * lastExpRadius C p l E)
      exact Set.subset_inter hV (hVb.trans (Metric.ball_subset_ball (by linarith)))
    · show W ⊆ E.ordinary.smaller ∩ Metric.ball (germPoint b) (lastExpRadius C p l E)
      exact Set.subset_inter hW ((hWV.trans hVb).trans (Metric.ball_subset_ball hr0))


/-!
## Section 5b: Evaluation of the last-band exponential tail
-/

open Hilbert16.PacketCalculus

open Classical in
private def repValue {d : ℕ} (f : LiftedFunction Tag d) (t : Tag) (x : ComplexSpace d) :
    ComplexSpace d → ℂ :=
  if h : Nonempty (RepresentativeAt f t x) then f.value h.some.representative else fun _ => 0

@[simp]
private lemma ordinaryProjection_input {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (z : ℂ) :
    ordinaryProjection (T.input z) = T.ordinary.value z := by
  funext j
  simp [ordinaryProjection, PacketTest.input]

private lemma repValue_jet_of_representative {d : ℕ} (g : LiftedFunction Tag d) {t : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt g t x)
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (repValue g t x) x =
      complexIndependentJet word (g.value r.representative) x := by
  classical
  have hne : Nonempty (RepresentativeAt g t x) := ⟨r⟩
  have hfun : repValue g t x = g.value hne.some.representative := by
    funext y
    simp only [repValue, dite_eq_left hne]
  rw [hfun]
  exact representative_jet_eq g hne.some r word

private lemma packetRegion_subset_domain {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (region : PacketRegion) :
    (match region with
      | .band => (T.geometry.room sign j).domain
      | .collar => (T.geometry.room sign j).collar
      | .fringe => (T.geometry.room sign j).fringe) ⊆ (T.geometry.room sign j).domain := by
  cases region with
  | band => intro z hz; exact hz
  | collar => intro z hz; exact hz.1
  | fringe => intro z hz; exact hz.1

private lemma complexIndependentJet_const_zero
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    complexIndependentJet word (fun _ : ComplexSpace (n + k) => (0 : ℂ)) x = 0 := by
  induction word generalizing x with
  | nil => rfl
  | cons _slot rest ih =>
    change fderiv ℝ (complexIndependentJet rest (fun _ : ComplexSpace (n + k) => (0 : ℂ))) x _ = 0
    rw [show complexIndependentJet rest (fun _ : ComplexSpace (n + k) => (0 : ℂ)) = fun _ => 0 from
      funext ih]
    rw [fderiv_const_apply]
    rfl

private def transportLifted {d : ℕ} {g g' : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (hg : g' = g) (hD : D' = D)
    (ev : LiftedEvaluation g D input) : LiftedEvaluation g' D' input where
  lift := ev.lift
  jet := ev.jet
  locally_represented := by
    subst hg
    subst hD
    exact ev.locally_represented

private def zeroConstEvaluation {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (lift : Tag) :
    LiftedEvaluation (liftedConstant Tag (n + k) 0) Set.univ T.input where
  lift := lift
  jet := fun _ _ => 0
  locally_represented := by
    intro z _
    refine ⟨Set.univ, lift, isOpen_univ, Set.mem_univ z, rfl, ?_⟩
    intro w _
    refine ⟨Set.mem_univ _, fun word => ?_⟩
    exact (complexIndependentJet_const_zero word (T.input w)).symm

private def expBackgroundRootEval (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) :
    LiftedEvaluation (liftedExp (C.background sign p l))
      (T.geometry.room sign p).domain T.input where
  lift := E.lift sign p
  jet := fun word z =>
    complexIndependentJet word
      (repValue (liftedExp (C.background sign p l)) (E.lift sign p) (T.input z))
      (T.input z)
  locally_represented := by
    classical
    intro z hz
    obtain ⟨Wset, r, hW, hzW, htag, hloc⟩ :=
      (E.background sign p l).locally_represented z hz
    have htag' : (liftedExp (C.background sign p l)).tag r = E.lift sign p :=
      htag.trans (E.background_lift sign p l)
    refine ⟨Wset, r, hW, hzW, htag', ?_⟩
    intro w hw
    have hx : T.input w ∈ (liftedExp (C.background sign p l)).domain r := (hloc w hw).1
    refine ⟨hx, ?_⟩
    intro word
    exact repValue_jet_of_representative (liftedExp (C.background sign p l))
      ⟨r, hx, htag'⟩ word

private def leafCoefDomain (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (X : LeafCoef C p l sign) : Set ℂ :=
  {z : ℂ | z ∈ T.ordinary.domain ∧ ∀ b₀ ∈ X.atoms,
    z ∈ E.backgroundRawDomain l sign (PacketLabel.leaf m (lastLeaf p b₀)) ∧
    T.ordinary.value z ∈
      ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain}

private def leafCoefEval (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (X : LeafCoef C p l sign) :
    LiftedEvaluation X.fn (leafCoefDomain C p l E sign X) T.input where
  lift := E.terminalLift sign
  jet := fun word z =>
    complexIndependentJet word (fun y => X.ord.value (ordinaryProjection y)) (T.input z)
  locally_represented := by
    classical
    intro z hz
    have hloc : ∀ b₀, b₀ ∈ X.atoms →
        ∃ (U : Set ℂ)
          (r : ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m (lastLeaf p b₀))).Representative),
          IsOpen U ∧ z ∈ U ∧
          ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m (lastLeaf p b₀))).tag r =
            E.terminalLift sign ∧
          ∀ w ∈ U ∩ E.backgroundRawDomain l sign (PacketLabel.leaf m (lastLeaf p b₀)),
            T.input w ∈
              ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m (lastLeaf p b₀))).domain r := by
      intro b₀ hb₀
      obtain ⟨U, r, hU, hzU, htag, hUdom⟩ :=
        (E.backgroundRaw l sign (PacketLabel.leaf m (lastLeaf p b₀))).locally_represented
          z (hz.2 b₀ hb₀).1
      exact ⟨U, r, hU, hzU, htag.trans (E.backgroundRaw_terminal_lift l sign (lastLeaf p b₀)),
        fun w hw => (hUdom w hw).1⟩
    choose U r hUopen hzU htag hUdom using hloc
    let Wset : Set ℂ := {w : ℂ | ∀ b₀ (hb₀ : b₀ ∈ X.atoms), w ∈ U b₀ hb₀}
    let rep : LeafFnRep C p l sign X.atoms :=
      { lift := E.terminalLift sign
        rep := r
        same_tag := htag }
    refine ⟨Wset, rep, isOpen_forall_mem_list X.atoms U hUopen, fun b₀ hb₀ => hzU b₀ hb₀, rfl, ?_⟩
    intro w ⟨hwW, hwD⟩
    have hord : ∀ b₀ ∈ X.atoms,
        ordinaryProjection (T.input w) ∈
          ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain := by
      intro b₀ hb₀
      rw [ordinaryProjection_input]
      exact (hwD.2 b₀ hb₀).2
    refine ⟨⟨X.atoms_domain (ordinaryProjection (T.input w)) hord, fun b₀ hb₀ => ?_⟩,
      fun _ => rfl⟩
    exact ⟨hUdom b₀ hb₀ w ⟨hwW b₀ hb₀, (hwD.2 b₀ hb₀).1⟩, hord b₀ hb₀⟩

private def lastExpDefaultLift {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) : Tag :=
  if h : α.1.val < m then E.lift sign ⟨α.1.val, h⟩ else E.terminalLift sign

open Classical in
private def lastExpEvalDomain (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if α = ⟨p.castSucc, (0 : Space p.val)⟩ then
    (T.geometry.room sign p).domain
  else if h : α.1.val = m ∧ ∀ (j : Fin α.1.val), j.val < p.val → α.2 j = 0 then
    leafCoefDomain C p l E sign
      ((lastExpSeries C p l sign).coef (α.2 ⟨p.val, h.1.symm ▸ p.isLt⟩))
  else
    Set.univ

private lemma lastExpEvalDomain_root (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) :
    lastExpEvalDomain C p l E sign ⟨p.castSucc, (0 : Space p.val)⟩ =
      (T.geometry.room sign p).domain := by
  unfold lastExpEvalDomain
  rw [ite_eq_left rfl]

private lemma lastExpEvalDomain_band_other (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (h : (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨p.castSucc, (0 : Space p.val)⟩) :
    lastExpEvalDomain C p l E sign ⟨j.castSucc, α⟩ = Set.univ := by
  unfold lastExpEvalDomain
  rw [ite_eq_right h, dite_eq_right]
  rintro ⟨hm, -⟩
  exact Nat.ne_of_lt j.isLt hm

private lemma lastExpEvalDomain_leaf_of_zero_before (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (ν : Space m) (h : ∀ (j : Fin m), j.val < p.val → ν j = 0) :
    lastExpEvalDomain C p l E sign (PacketLabel.leaf m ν) =
      leafCoefDomain C p l E sign ((lastExpSeries C p l sign).coef (ν p)) := by
  have hne : PacketLabel.leaf m ν ≠ ⟨p.castSucc, (0 : Space p.val)⟩ := by
    intro heq
    have : m = p.val := congrArg (fun x : PacketLabel m => x.1.val) heq
    exact Nat.ne_of_gt p.isLt this
  have h2 : (PacketLabel.leaf m ν).1.val = m ∧
      ∀ (j : Fin (PacketLabel.leaf m ν).1.val), j.val < p.val → (PacketLabel.leaf m ν).2 j = 0 :=
    ⟨rfl, fun j hj => h ⟨j.val, j.isLt⟩ hj⟩
  unfold lastExpEvalDomain
  rw [ite_eq_right hne, dite_eq_left h2]
  rfl

private lemma lastExpEvalDomain_leaf_of_not_zero_before (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (ν : Space m) (h : ¬ ∀ (j : Fin m), j.val < p.val → ν j = 0) :
    lastExpEvalDomain C p l E sign (PacketLabel.leaf m ν) = Set.univ := by
  have hne : PacketLabel.leaf m ν ≠ ⟨p.castSucc, (0 : Space p.val)⟩ := by
    intro heq
    have : m = p.val := congrArg (fun x : PacketLabel m => x.1.val) heq
    exact Nat.ne_of_gt p.isLt this
  have h2 : ¬ ((PacketLabel.leaf m ν).1.val = m ∧
      ∀ (j : Fin (PacketLabel.leaf m ν).1.val), j.val < p.val → (PacketLabel.leaf m ν).2 j = 0) := by
    rintro ⟨_, hzero⟩
    exact h fun j hj => hzero ⟨j.val, j.isLt⟩ hj
  unfold lastExpEvalDomain
  rw [ite_eq_right hne, dite_eq_right h2]

private lemma leafCoefDomain_open (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (X : LeafCoef C p l sign) : IsOpen (leafCoefDomain C p l E sign X) := by
  have hU : ∀ b₀ (_ : b₀ ∈ X.atoms),
      IsOpen (E.backgroundRawDomain l sign (PacketLabel.leaf m (lastLeaf p b₀)) ∩
        (T.ordinary.domain ∩ T.ordinary.value ⁻¹'
          ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain)) :=
    fun b₀ _ => (E.backgroundRawDomain_open _ _ _).inter
      (T.ordinary.holomorphic.continuousOn.isOpen_inter_preimage T.ordinary.domain_open
        ((C.backgroundAtlas l).coefficient sign (lastLeaf p b₀)).domain_open)
  have h := T.ordinary.domain_open.inter (isOpen_forall_mem_list X.atoms _ hU)
  convert h using 1
  ext z
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun b₀ hb₀ => ⟨(h b₀ hb₀).1, hz, (h b₀ hb₀).2⟩⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun b₀ hb₀ => ⟨(h b₀ hb₀).1, (h b₀ hb₀).2.2⟩⟩

private lemma lastExpEvalDomain_open (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) : IsOpen (lastExpEvalDomain C p l E sign α) := by
  unfold lastExpEvalDomain
  split_ifs
  · exact (T.geometry.room sign p).isOpen_domain
  · exact leafCoefDomain_open C p l E sign _
  · exact isOpen_univ

open Classical in
private def lastExpEvalRaw (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation (lastExpRaw C p l sign α) (lastExpEvalDomain C p l E sign α) T.input :=
  if h1 : α = ⟨p.castSucc, (0 : Space p.val)⟩ then
    transportLifted
      (by unfold lastExpRaw; rw [ite_eq_left h1])
      (by unfold lastExpEvalDomain; rw [ite_eq_left h1])
      (expBackgroundRootEval C p l E sign)
  else if h2 : α.1.val = m ∧ ∀ (j : Fin α.1.val), j.val < p.val → α.2 j = 0 then
    transportLifted
      (by unfold lastExpRaw; rw [ite_eq_right h1, dite_eq_left h2])
      (by unfold lastExpEvalDomain; rw [ite_eq_right h1, dite_eq_left h2])
      (leafCoefEval C p l E sign
        ((lastExpSeries C p l sign).coef (α.2 ⟨p.val, h2.1.symm ▸ p.isLt⟩)))
  else
    transportLifted
      (by unfold lastExpRaw; rw [ite_eq_right h1, dite_eq_right h2])
      (by unfold lastExpEvalDomain; rw [ite_eq_right h1, dite_eq_right h2])
      (zeroConstEvaluation (lastExpDefaultLift E sign α))

private lemma lastExpEvalRaw_root_jet (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (lastExpEvalRaw C p l E sign ⟨p.castSucc, (0 : Space p.val)⟩).jet word z =
      complexIndependentJet word
        (repValue (liftedExp (C.background sign p l)) (E.lift sign p) (T.input z))
        (T.input z) := by
  unfold lastExpEvalRaw
  rw [dite_eq_left rfl]
  rfl

private lemma lastExpEvalRaw_band_other_jet (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (h : (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨p.castSucc, (0 : Space p.val)⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (lastExpEvalRaw C p l E sign ⟨j.castSucc, α⟩).jet word z = 0 := by
  have h2 : ¬ ((⟨j.castSucc, α⟩ : PacketLabel m).1.val = m ∧
      ∀ (i : Fin (⟨j.castSucc, α⟩ : PacketLabel m).1.val),
        i.val < p.val → (⟨j.castSucc, α⟩ : PacketLabel m).2 i = 0) := by
    rintro ⟨hm, -⟩
    exact Nat.ne_of_lt j.isLt hm
  unfold lastExpEvalRaw
  rw [dite_eq_right h, dite_eq_right h2]
  rfl

private lemma lastExpEvalRaw_leaf_jet_of_zero_before (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (ν : Space m) (h : ∀ (j : Fin m), j.val < p.val → ν j = 0)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (lastExpEvalRaw C p l E sign (PacketLabel.leaf m ν)).jet word z =
      complexIndependentJet word
        (fun y => ((lastExpSeries C p l sign).coef (ν p)).ord.value (ordinaryProjection y))
        (T.input z) := by
  have hne : PacketLabel.leaf m ν ≠ ⟨p.castSucc, (0 : Space p.val)⟩ := by
    intro heq
    have : m = p.val := congrArg (fun x : PacketLabel m => x.1.val) heq
    exact Nat.ne_of_gt p.isLt this
  have h2 : (PacketLabel.leaf m ν).1.val = m ∧
      ∀ (j : Fin (PacketLabel.leaf m ν).1.val), j.val < p.val → (PacketLabel.leaf m ν).2 j = 0 :=
    ⟨rfl, fun j hj => h ⟨j.val, j.isLt⟩ hj⟩
  unfold lastExpEvalRaw
  rw [dite_eq_right hne, dite_eq_left h2]
  rfl

private lemma lastExpEvalRaw_leaf_jet_of_not_zero_before (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (ν : Space m) (h : ¬ ∀ (j : Fin m), j.val < p.val → ν j = 0)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (lastExpEvalRaw C p l E sign (PacketLabel.leaf m ν)).jet word z = 0 := by
  have hne : PacketLabel.leaf m ν ≠ ⟨p.castSucc, (0 : Space p.val)⟩ := by
    intro heq
    have : m = p.val := congrArg (fun x : PacketLabel m => x.1.val) heq
    exact Nat.ne_of_gt p.isLt this
  have h2 : ¬ ((PacketLabel.leaf m ν).1.val = m ∧
      ∀ (j : Fin (PacketLabel.leaf m ν).1.val), j.val < p.val → (PacketLabel.leaf m ν).2 j = 0) := by
    rintro ⟨_, hzero⟩
    exact h fun j hj => hzero ⟨j.val, j.isLt⟩ hj
  unfold lastExpEvalRaw
  rw [dite_eq_right hne, dite_eq_right h2]
  rfl

private lemma lastExpEvalRaw_lift (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    (lastExpEvalRaw C p l E sign ⟨j.castSucc, α⟩).lift = E.lift sign j := by
  unfold lastExpEvalRaw
  by_cases h1 : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, (0 : Space p.val)⟩
  · have hj : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst h1)
    rw [dite_eq_left h1]
    subst hj
    rfl
  · have h2 : ¬ ((⟨j.castSucc, α⟩ : PacketLabel m).1.val = m ∧
        ∀ (i : Fin (⟨j.castSucc, α⟩ : PacketLabel m).1.val),
          i.val < p.val → (⟨j.castSucc, α⟩ : PacketLabel m).2 i = 0) := by
      rintro ⟨hm, -⟩
      exact Nat.ne_of_lt j.isLt hm
    rw [dite_eq_right h1, dite_eq_right h2]
    show lastExpDefaultLift E sign ⟨j.castSucc, α⟩ = E.lift sign j
    unfold lastExpDefaultLift
    rw [dite_eq_left (show (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m from j.isLt)]
    rfl

private lemma lastExpEvalRaw_terminal_lift (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (ν : Space m) :
    (lastExpEvalRaw C p l E sign (PacketLabel.leaf m ν)).lift = E.terminalLift sign := by
  have hne : PacketLabel.leaf m ν ≠ ⟨p.castSucc, (0 : Space p.val)⟩ := by
    intro heq
    have : m = p.val := congrArg (fun x : PacketLabel m => x.1.val) heq
    exact Nat.ne_of_gt p.isLt this
  unfold lastExpEvalRaw
  rw [dite_eq_right hne]
  split_ifs with h2
  · rfl
  · show lastExpDefaultLift E sign (PacketLabel.leaf m ν) = E.terminalLift sign
    unfold lastExpDefaultLift
    have hnot : ¬ (PacketLabel.leaf m ν).1.val < m := Nat.lt_irrefl m
    rw [dite_eq_right hnot]

private theorem lastExpBandDomain (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    (T.geometry.room sign j).domain ⊆ lastExpEvalDomain C p l E sign ⟨j.castSucc, α⟩ := by
  by_cases eq : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
  · have hj : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst eq)
    rw [eq, lastExpEvalDomain_root, hj]
  · rw [lastExpEvalDomain_band_other C p l E sign j α eq]
    exact Set.subset_univ _

private theorem lastExpCoverage (C : PacketCore Tag F n b) (p l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T) {z : ℂ}
    (covered : T.CoverAt E.domain E.backgroundRawDomain z)
    (sign : Bool) (α : PacketLabel m)
    (used : T.MainDemandAt (tailRequested p 0 R) sign α z) :
    z ∈ lastExpEvalDomain C p l E sign α := by
  classical
  rcases used with ⟨j, a, rfl, _, hz⟩ | ⟨u, hu, hnone, rfl, rfl, hguard, hz⟩
  · exact lastExpBandDomain C p l E sign j a hz.1
  · change u ∈ R.domainUses at hu
    unfold lastExpEvalDomain
    split_ifs with h1 h2
    · have hlab : u.label.1.val = p.val := by rw [h1]; rfl
      rcases hguard with hown | ⟨hnext, hreg⟩ | hm
      · have howner : u.owner = p := Fin.ext (hown.trans hlab)
        rw [← howner]
        exact T.ownerRegion_subset_domain _ _ _ hz
      · rw [hreg] at hz
        have hlt : u.owner.val + 1 < m := by omega
        have eq : (⟨u.owner.val + 1, hlt⟩ : Fin m) = p := Fin.ext (hnext.trans hlab)
        rw [← eq]
        exact T.geometry.fringe_overlap u.sign u.owner hlt hz
      · exact absurd (hlab.symm.trans hm) (Nat.ne_of_lt p.isLt)
    · have hlt : p.val < u.label.1.val := h2.1.symm ▸ p.isLt
      have hcoord : u.label.2 ⟨p.val, hlt⟩ = labelLeafCoord p u.label := by
        unfold labelLeafCoord
        rw [dite_eq_left hlt]
      rw [hcoord]

      refine ⟨(T.room_ordinary_range
        ( T.ownerRegion_subset_domain u.sign u.owner u.region hz)).1, fun b₀ hb₀ => ?_⟩
      have hubg_extra :
          (⟨u.sign, PacketLabel.leaf m (lastLeaf p b₀), some l, u.owner, u.region⟩ :
            PacketDomainUse m) ∈ lastExpExtraUses C p l R := by
        unfold lastExpExtraUses
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [List.mem_flatMap]
        refine ⟨u, List.mem_filter.mpr ⟨hu, decide_eq_true hnone⟩, ?_⟩
        exact List.mem_map.mpr ⟨b₀, hb₀, rfl⟩
      have hubg_W :
          (⟨u.sign, PacketLabel.leaf m (lastLeaf p b₀), some l, u.owner, u.region⟩ :
            PacketDomainUse m) ∈ W.domainUses :=
        hW.2.2.2.1 _ (List.mem_append_right _ hubg_extra)
      have hz_bg : z ∈ E.backgroundRawDomain l u.sign (PacketLabel.leaf m (lastLeaf p b₀)) :=
        covered.2 _ hubg_W l rfl (Or.inr (Or.inr rfl)) hz
      have hz_room : z ∈ (T.geometry.room u.sign u.owner).domain :=
        T.ownerRegion_subset_domain u.sign u.owner u.region hz
      have hy_W : T.ordinary.value z ∈ W.ordinary.larger :=
        (T.room_ordinary_range hz_room).2
      have hy_ball : T.ordinary.value z ∈
          Metric.ball (germPoint b) (2 * lastExpRadius C p l R) :=
        (hW.2.2.2.2.2.2.2.2.2.2.2.2.1 hy_W).2
      have hsb_mem : (u.sign, b₀) ∈ lastExpAtoms C p l R := by
        unfold lastExpAtoms
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [List.mem_flatMap]
        exact ⟨u, hu, List.mem_map.mpr ⟨b₀, hb₀, rfl⟩⟩
      have hrad : lastExpRadius C p l R ≤ atomRadius C p l (u.sign, b₀) :=
        lastExpRadius_le_of_mem C p l R hsb_mem
      have hy_cball : T.ordinary.value z ∈
          Metric.closedBall (germPoint b) (3 * lastExpRadius C p l R) := by
        have hpos := lastExpRadius_pos C p l R
        exact Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith) hy_ball)
      exact ⟨hz_bg, closedBall_subset_bg_domain_of_le C p l u.sign b₀ hrad hy_cball⟩
    · exact Set.mem_univ _

private def lastExpEval (C : PacketCore Tag F n b) (p : Fin m) (hp0 : 0 < p.val)
    (hlast : p.val + 1 = m) (l : Fin m) (R : PacketRequest m n k b)
    (W : PacketRequest m n k b) (hW : (lastExpDemand C p l R).Refines W)
    (T : PacketTest F n b W) (E : PacketEvaluation C T) :
    TailEvalOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l) E where
  room := T.tailRoom_of_backstep hW.2.2.2.2.2.2.2.2.2.2.1
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  domain := lastExpEvalDomain C p l E
  domain_open := lastExpEvalDomain_open C p l E
  raw := lastExpEvalRaw C p l E
  lift := lastExpEvalRaw_lift C p l E
  terminal_lift := lastExpEvalRaw_terminal_lift C p l E
  requested := fun sign j α _ _ hz => lastExpBandDomain C p l E sign j α
    (T.ownerRegion_onTail_subset (T.tailRoom_of_backstep (S := tailRequested p 0 R) hW.2.2.2.2.2.2.2.2.2.2.1) sign j .band hz.1).1
  domain_uses := by
    intro u hu hb ho z hz
    exact lastExpCoverage C p l hW E (E.coverAtOfWindow
      ⟨(sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 T.workingAnchor).trans hz.2.1, hz.2.2⟩)
        u.sign u.label (Or.inr ⟨u, hu, hb, rfl, rfl, ho,
          T.ownerRegion_onTail_subset (T.tailRoom_of_backstep (S := tailRequested p 0 R) hW.2.2.2.2.2.2.2.2.2.2.1) _ _ _ hz.1⟩)

/-! ## Section 5c: Growth, Sources, and Label Bounds -/

private theorem list_sum_map_mul_left {α : Type*} (l : List α) (a : ℂ) (f : α → ℂ) :
    ((l.map fun v => a * f v).sum) = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [mul_add, ih]

private theorem list_sum_map_mul_right {α : Type*} (l : List α) (f : α → ℂ) (b : ℂ) :
    ((l.map f).sum) * b = ((l.map fun v => f v * b).sum) := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [add_mul, ih]

private theorem list_sum_congr {α β : Type*} [AddCommMonoid β] (l : List α) (f g : α → β)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : f a = g a := h a (by simp)
    have h2 : (l.map f).sum = (l.map g).sum :=
      ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, h1, h2]

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = ((l.map fun a => (f a).sum).sum) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem norm_list_sum_le_map {α : Type*} (l : List α) (f : α → ℂ) :
    ‖(l.map f).sum‖ ≤ (l.map fun a => ‖f a‖).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add_right ih _)

private theorem list_sum_le_sum_map {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private def expJetSplit {d : ℕ} (s₀ : ComplexDerivativeSlot d) :
    List (List (ComplexDerivativeSlot d)) → List (List (List (ComplexDerivativeSlot d)))
  | [] => []
  | u :: us => ((s₀ :: u) :: us) :: ((expJetSplit s₀ us).map fun rest => u :: rest)

private def expJetForm {d : ℕ} : List (ComplexDerivativeSlot d) →
    List (ℂ × List (List (ComplexDerivativeSlot d)))
  | [] => [(1, [])]
  | s₀ :: ss => (expJetForm ss).flatMap fun (c, us) =>
      ((expJetSplit s₀ us).map fun vs => (c, vs)) ++ [(c, us ++ [[s₀]])]

private def expJetEval {d : ℕ} (terms : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (h : ComplexSpace d → ℂ) (x : ComplexSpace d) : ℂ :=
  ((terms.map fun (c, us) => c * ((us.map fun u => complexIndependentJet u h x).prod)).sum)

private def expJetSummand {d : ℕ} (h : ComplexSpace d → ℂ)
    (p : ℂ × List (List (ComplexDerivativeSlot d))) : ComplexSpace d → ℂ :=
  fun y => match p with
    | (c, us) => c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))

private theorem expJetEval_mul_exp {d : ℕ}
    (terms : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (h : ComplexSpace d → ℂ) (y : ComplexSpace d) :
    expJetEval terms h y * Complex.exp (h y) =
      ((terms.map fun (c, us) =>
        c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))).sum) := by
  unfold expJetEval
  rw [list_sum_map_mul_right]
  apply list_sum_congr
  intro p _
  obtain ⟨c, us⟩ := p
  ring

private theorem expJetEval_flatMap {d : ℕ}
    (l : List (ℂ × List (List (ComplexDerivativeSlot d))))
    (f : ℂ × List (List (ComplexDerivativeSlot d)) →
      List (ℂ × List (List (ComplexDerivativeSlot d))))
    (h : ComplexSpace d → ℂ) (x : ComplexSpace d) :
    expJetEval (l.flatMap f) h x = ((l.map fun a => expJetEval (f a) h x).sum) := by
  unfold expJetEval
  rw [List.map_flatMap, list_sum_flatMap]

private theorem differentiableAt_list_prod_single {d : ℕ}
    (us : List (List (ComplexDerivativeSlot d))) (h : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hh : ∀ u ∈ us, DifferentiableAt ℝ (complexIndependentJet u h) x) :
    DifferentiableAt ℝ (fun y => ((us.map fun u => complexIndependentJet u h y).prod)) x := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have h1 : DifferentiableAt ℝ (complexIndependentJet u h) x := hh u (by simp)
    have h2 : DifferentiableAt ℝ (fun y => ((us.map fun u => complexIndependentJet u h y).prod)) x :=
      ih (fun v hv => hh v (by simp [hv]))
    have heq : (fun y => (((u :: us).map fun u => complexIndependentJet u h y).prod)) =
        (fun y => complexIndependentJet u h y *
          ((us.map fun u => complexIndependentJet u h y).prod)) := by
      funext y
      simp only [List.map_cons, List.prod_cons]
    rw [heq]
    exact h1.mul h2

private theorem differentiableAt_mapped_sum_expBg
    {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : List α) (G : α → V → ℂ) (x : V)
    (hG : ∀ a ∈ L, DifferentiableAt ℝ (G a) x) :
    DifferentiableAt ℝ (fun y => (L.map fun a => G a y).sum) x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hfun : (fun y => ((a :: L).map fun b => G b y).sum) =
        fun y => G a y + (L.map fun b => G b y).sum := by
      funext y
      simp [List.sum_cons]
    rw [hfun]
    exact (hG a (by simp)).add (ih fun b hb => hG b (by simp [hb]))

private theorem fderiv_mapped_sum_expBg
    {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : List α) (G : α → V → ℂ) (x v : V)
    (hG : ∀ a ∈ L, DifferentiableAt ℝ (G a) x) :
    fderiv ℝ (fun y => (L.map fun a => G a y).sum) x v =
      (L.map fun a => fderiv ℝ (G a) x v).sum := by
  induction L with
  | nil => simp [fderiv_fun_const]
  | cons a L ih =>
    have ha : DifferentiableAt ℝ (G a) x := hG a (by simp)
    have hL : ∀ b ∈ L, DifferentiableAt ℝ (G b) x := fun b hb => hG b (by simp [hb])
    have hfun : (fun y => ((a :: L).map fun b => G b y).sum) =
        fun y => G a y + (L.map fun b => G b y).sum := by
      funext y
      simp [List.sum_cons]
    rw [hfun, fderiv_fun_add ha (differentiableAt_mapped_sum_expBg L G x hL)]
    simp only [add_apply, List.map_cons, List.sum_cons]
    exact congrArg (fderiv ℝ (G a) x v + ·) (ih hL)

private theorem fderiv_prod_jetSplit {d : ℕ} (s₀ : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) (h : ComplexSpace d → ℂ)
    (D : Set (ComplexSpace d)) (_hD : IsOpen D)
    (hh : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u h) y) :
    ∀ x ∈ D, fderiv ℝ (fun y => ((us.map fun u => complexIndependentJet u h y).prod) *
      Complex.exp (h y)) x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
      (((expJetSplit s₀ us).map fun vs => ((vs.map fun u => complexIndependentJet u h x).prod)).sum
        + ((us.map fun u => complexIndependentJet u h x).prod) * complexIndependentJet [s₀] h x) *
      Complex.exp (h x) := by
  intro x hx
  induction us with
  | nil =>
    simp only [List.map_nil, List.prod_nil, expJetSplit, List.map_nil, List.sum_nil,
      zero_add, one_mul]
    have hexp : HasFDerivAt (fun y => Complex.exp (h y))
        ((Complex.exp (h x)) • fderiv ℝ h x) x :=
      ((hh [] x hx).hasFDerivAt).cexp
    have hJ : fderiv ℝ h x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        complexIndependentJet [s₀] h x := rfl
    rw [hexp.fderiv, smul_apply, smul_eq_mul, hJ, mul_comm]
  | cons u us ih =>
    have hJu : DifferentiableAt ℝ (fun y => complexIndependentJet u h y) x := hh u x hx
    have hrest : DifferentiableAt ℝ
        (fun y => ((us.map fun u => complexIndependentJet u h y).prod) *
          Complex.exp (h y)) x :=
      ((differentiableAt_list_prod_single us h x (fun u _ => hh u x hx)).mul
        (((hh [] x hx).hasFDerivAt.cexp).differentiableAt))
    have hassoc : (fun y => (((u :: us).map fun u => complexIndependentJet u h y).prod) *
        Complex.exp (h y)) =
        ((fun y => complexIndependentJet u h y) *
          fun y => (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))) := by
      funext y
      simp only [List.map_cons, List.prod_cons, Pi.mul_apply, mul_assoc]
    have hmul := fderiv_mul hJu hrest
    have hcons : fderiv ℝ (fun y => complexIndependentJet u h y) x
        (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        complexIndependentJet (s₀ :: u) h x := rfl
    rw [hassoc, hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hcons, ih]
    simp only [expJetSplit, List.map_cons, List.map_map, List.prod_cons, List.sum_cons,
      list_sum_map_mul_left, Function.comp_def, mul_assoc]
    ring

open Filter in
open scoped Topology in
private theorem expJetForm_correct {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (h : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hh : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u h) y) :
    ∀ x ∈ D, complexIndependentJet w (fun y => Complex.exp (h y)) x =
      expJetEval (expJetForm w) h x * Complex.exp (h x) := by
  intro x hx
  induction w generalizing x with
  | nil =>
    simp only [complexIndependentJet, expJetForm, expJetEval, List.map_cons,
      List.map_nil, List.prod_nil, mul_one, one_mul, List.sum_cons, List.sum_nil,
      add_zero]
  | cons s₀ ss ih =>
    have hss : ∀ y ∈ D, complexIndependentJet ss (fun y => Complex.exp (h y)) y =
        expJetEval (expJetForm ss) h y * Complex.exp (h y) :=
      fun y hy => ih y hy
    have heq : (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) =ᶠ[𝓝 x]
        complexIndependentJet ss (fun y => Complex.exp (h y)) := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact (hss y hy).symm
    have hdiffF : ∀ a ∈ expJetForm ss, DifferentiableAt ℝ (expJetSummand h a) x := by
      intro a _
      obtain ⟨c, us⟩ := a
      show DifferentiableAt ℝ
        (fun y => c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y))) x
      apply DifferentiableAt.const_mul
      exact ((differentiableAt_list_prod_single us h x (fun u _ => hh u x hx)).mul
        (((hh [] x hx).hasFDerivAt.cexp).differentiableAt))
    have hG : (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) =
        (fun y => (((expJetForm ss).map fun a => expJetSummand h a y).sum)) := by
      funext y
      rw [expJetEval_mul_exp]
      apply list_sum_congr
      intro p _
      obtain ⟨c, us⟩ := p
      rfl
    have hE : DifferentiableAt ℝ (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) x := by
      rw [hG]
      exact differentiableAt_mapped_sum_expBg (expJetForm ss) (expJetSummand h) x hdiffF
    have hLHS : complexIndependentJet (s₀ :: ss) (fun y => Complex.exp (h y)) x =
        fderiv ℝ (fun y => expJetEval (expJetForm ss) h y * Complex.exp (h y)) x
          (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) := by
      have h1 : complexIndependentJet (s₀ :: ss) (fun y => Complex.exp (h y)) x =
          fderiv ℝ (complexIndependentJet ss (fun y => Complex.exp (h y))) x
            (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) := rfl
      rw [h1, ((hE.hasFDerivAt).congr_of_eventuallyEq heq.symm).fderiv]
    have hterm : ∀ (c : ℂ) (us : List (List (ComplexDerivativeSlot d))),
        fderiv ℝ (fun y => expJetSummand h (c, us) y) x
          (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        ((c * (((expJetSplit s₀ us).map fun vs =>
            ((vs.map fun u => complexIndependentJet u h x).prod)).sum))
          + c * (((us.map fun u => complexIndependentJet u h x).prod) *
            complexIndependentJet [s₀] h x)) * Complex.exp (h x) := by
      intro c us
      have hP : DifferentiableAt ℝ
          (fun y => ((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y)) x :=
        ((differentiableAt_list_prod_single us h x (fun u _ => hh u x hx)).mul
          (((hh [] x hx).hasFDerivAt.cexp).differentiableAt))
      show fderiv ℝ
        (fun y => c * (((us.map fun u => complexIndependentJet u h y).prod) * Complex.exp (h y)))
        x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) = _
      rw [fderiv_const_mul hP, smul_apply,
        fderiv_prod_jetSplit s₀ us h D hD hh x hx, smul_eq_mul, ← mul_assoc, mul_add]
    have hRHS : expJetEval (expJetForm (s₀ :: ss)) h x * Complex.exp (h x) =
        ((((expJetForm ss).map fun (c, us) =>
          (((expJetSplit s₀ us).map fun vs =>
            c * ((vs.map fun u => complexIndependentJet u h x).prod)).sum) +
          c * (((us.map fun u => complexIndependentJet u h x).prod) *
            complexIndependentJet [s₀] h x))).sum) * Complex.exp (h x) := by
      rw [show expJetForm (s₀ :: ss) = (expJetForm ss).flatMap (fun (c, us) =>
        ((expJetSplit s₀ us).map fun vs => (c, vs)) ++ [(c, us ++ [[s₀]])]) from rfl,
        expJetEval_flatMap]
      congr 1
      apply list_sum_congr
      intro p _
      obtain ⟨c, us⟩ := p
      simp only [expJetEval, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.prod_append, List.prod_cons, List.prod_nil,
        mul_one, Function.comp_def, List.map_map]
    have hdist : fderiv ℝ (fun y => (((expJetForm ss).map fun a => expJetSummand h a y).sum)) x
        (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
        (((expJetForm ss).map fun a => fderiv ℝ (fun y => expJetSummand h a y) x
          (Pi.single s₀.1 (if s₀.2 then Complex.I else 1))).sum) :=
      fderiv_mapped_sum_expBg (expJetForm ss) (expJetSummand h) x _ hdiffF
    rw [hLHS, hG, hdist, hRHS, list_sum_map_mul_right]
    apply list_sum_congr
    intro p _
    obtain ⟨c, us⟩ := p
    show fderiv ℝ (fun y => expJetSummand h (c, us) y) x
      (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
      ((((expJetSplit s₀ us).map fun vs =>
        c * ((vs.map fun u => complexIndependentJet u h x).prod)).sum) +
        c * (((us.map fun u => complexIndependentJet u h x).prod) *
          complexIndependentJet [s₀] h x)) * Complex.exp (h x)
    rw [hterm c us, list_sum_map_mul_left]

private theorem expJetSplit_mem_sublist {d : ℕ} (s₀ : ComplexDerivativeSlot d)
    (ss : List (ComplexDerivativeSlot d)) :
    ∀ (us : List (List (ComplexDerivativeSlot d)))
      (vs : List (List (ComplexDerivativeSlot d))),
      vs ∈ expJetSplit s₀ us → (∀ u₀ ∈ us, u₀.Sublist ss) →
      ∀ u ∈ vs, u.Sublist (s₀ :: ss) := by
  intro us
  induction us with
  | nil =>
    intro vs hvs _ _ _
    simp only [expJetSplit, List.mem_nil_iff] at hvs
  | cons u₀ us ih =>
    intro vs hvs hus u hu
    simp only [expJetSplit, List.mem_cons, List.mem_map] at hvs
    obtain (rfl | ⟨rest, hrest, rfl⟩) := hvs
    · simp only [List.mem_cons] at hu
      obtain (rfl | hmem) := hu
      · exact (hus u₀ List.mem_cons_self).cons_cons s₀
      · exact (hus u (List.mem_cons_of_mem _ hmem)).cons _
    · simp only [List.mem_cons] at hu
      obtain (huEq | hmem) := hu
      · rw [huEq]
        exact (hus u₀ List.mem_cons_self).cons _
      · exact ih rest hrest (fun u' h' => hus u' (List.mem_cons_of_mem _ h')) u hmem

private theorem expJetForm_mem_sublist {d : ℕ} :
    ∀ (w : List (ComplexDerivativeSlot d))
      (p : ℂ × List (List (ComplexDerivativeSlot d))), p ∈ expJetForm w →
      ∀ u ∈ p.2, u.Sublist w := by
  intro w
  induction w with
  | nil =>
    intro p hp u hu
    simp only [expJetForm, List.mem_singleton] at hp
    subst hp
    simp at hu
  | cons s₀ ss ih =>
    intro p hp u hu
    simp only [expJetForm, List.mem_flatMap] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    obtain ⟨c, us⟩ := q
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpq
    obtain (⟨vs, hvs, hvsP⟩ | hsing) := hpq
    · subst hvsP
      simp only at hu
      exact expJetSplit_mem_sublist s₀ ss us vs hvs
        (fun u' hu' => ih (c, us) hq u' hu') u hu
    · subst hsing
      simp only [List.mem_append, List.mem_singleton] at hu
      obtain (hmem | hlast) := hu
      · exact (ih (c, us) hq u hmem).cons _
      · subst hlast
        exact (List.nil_sublist ss).cons_cons s₀

private theorem expJetSplit_length {d : ℕ} (s : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) :
    (expJetSplit s us).length = us.length := by
  induction us with
  | nil => rfl
  | cons _ us ih => simp [expJetSplit, ih]

private theorem expJetSplit_piece_length {d : ℕ} (s : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) :
    ∀ vs ∈ expJetSplit s us, vs.length = us.length := by
  induction us with
  | nil =>
    intro vs hvs
    simp [expJetSplit] at hvs
  | cons _ us ih =>
    intro vs hvs
    simp only [expJetSplit, List.mem_cons, List.mem_map] at hvs
    rcases hvs with hhead | ⟨rest, hrest, heq⟩
    · subst vs; simp
    · subst vs
      have hlen := ih rest hrest
      simp only [List.length_cons]
      omega

private theorem expJetForm_coeff_one_local {d : ℕ} :
    ∀ (w : List (ComplexDerivativeSlot d)) (p : ℂ × List (List (ComplexDerivativeSlot d))),
      p ∈ expJetForm w → p.1 = 1 := by
  intro w
  induction w with
  | nil =>
    intro p hp
    simp only [expJetForm, List.mem_singleton] at hp
    simp [hp]
  | cons _ w ih =>
    intro p hp
    simp only [expJetForm, List.mem_flatMap] at hp
    obtain ⟨q, hq, hp⟩ := hp
    rcases q with ⟨c, us⟩
    have hc : c = 1 := ih (c, us) hq
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨vs, _, rfl⟩ | hp
    · simp [hc]
    · subst p; simp [hc]

private theorem expJetForm_piece_count_local {d : ℕ} :
    ∀ (w : List (ComplexDerivativeSlot d))
      (p : ℂ × List (List (ComplexDerivativeSlot d))),
      p ∈ expJetForm w → p.2.length ≤ w.length := by
  intro w
  induction w with
  | nil =>
    intro p hp
    simp only [expJetForm, List.mem_singleton] at hp
    subst p; simp
  | cons s w ih =>
    intro p hp
    simp only [expJetForm, List.mem_flatMap] at hp
    obtain ⟨q, hq, hp⟩ := hp
    rcases q with ⟨c, us⟩
    have hus : us.length ≤ w.length := ih (c, us) hq
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨vs, hvs, rfl⟩ | hp
    · have hlen := expJetSplit_piece_length s us vs hvs
      simp only [List.length_cons]
      omega
    · subst p
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem expJetForm_shape {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    ∀ p ∈ expJetForm w, p.1 = 1 ∧ p.2.length ≤ w.length :=
  fun p hp => ⟨expJetForm_coeff_one_local w p hp, expJetForm_piece_count_local w p hp⟩

private theorem list_sum_map_const {α β : Type*} [Semiring β] (l : List α) (c : β) :
    (l.map fun _ => c).sum = (l.length : β) * c := by
  induction l with
  | nil => simp
  | cons _ l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    rw [ih, add_mul, one_mul]
    ac_rfl

private theorem list_sum_le_sum_map_nat {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem expJetForm_length_le_factorial {d : ℕ} :
    ∀ w : List (ComplexDerivativeSlot d),
      (expJetForm w).length ≤ w.length.factorial := by
  intro w
  induction w with
  | nil => simp [expJetForm]
  | cons s w ih =>
    have hflat :
        (expJetForm (s :: w)).length =
          ((expJetForm w).map fun p => p.2.length + 1).sum := by
      simp [expJetForm, expJetSplit_length]
    have hterm : ∀ p ∈ expJetForm w, p.2.length + 1 ≤ w.length + 1 := by
      intro p hp
      have hp' := expJetForm_piece_count_local w p hp
      omega
    have hsum := list_sum_le_sum_map_nat (expJetForm w)
      (fun p => p.2.length + 1) (fun _ => w.length + 1) hterm
    rw [hflat]
    calc
      ((expJetForm w).map fun p => p.2.length + 1).sum
          ≤ ((expJetForm w).map fun _ => w.length + 1).sum := hsum
      _ = (w.length + 1) * (expJetForm w).length := by
        rw [list_sum_map_const]
        exact Nat.mul_comm _ _
      _ ≤ (w.length + 1) * w.length.factorial := Nat.mul_le_mul_left _ ih
      _ = (w.length + 1).factorial := by rw [Nat.factorial_succ]
      _ = (s :: w).length.factorial := by simp

private theorem list_prod_le_pow_of_bound (l : List ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h0 : ∀ a ∈ l, 0 ≤ a) (hl : ∀ a ∈ l, a ≤ A) : l.prod ≤ A ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : ∀ b ∈ l, b ≤ A := fun b hb => hl b (by simp [hb])
    have hprod_nonneg : 0 ≤ l.prod := List.prod_nonneg fun b hb => h0 b (by simp [hb])
    calc
      (a :: l).prod = a * l.prod := by simp
      _ ≤ A * (A ^ l.length) :=
        mul_le_mul ha (ih (fun b hb => h0 b (by simp [hb])) hl') hprod_nonneg hA
      _ = A ^ (a :: l).length := by simp [pow_succ, mul_comm]

private theorem norm_list_prod_le_local {α : Type*} (l : List α) (f : α → ℂ) :
    ‖(l.map f).prod‖ ≤ (l.map fun a => ‖f a‖).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

private theorem jet_contDiffAt_local {d : ℕ} (F : ComplexSpace d → ℂ)
    (w : List (ComplexDerivativeSlot d)) (y : ComplexSpace d)
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => complexIndependentJet w F x) y := by
  induction w with
  | nil => exact hF
  | cons slot rest ih =>
    obtain ⟨j, imag⟩ := slot
    have hbundled :
        ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fun x => complexIndependentJet rest F x)) y :=
      ih.fderiv_right (by simp)
    have happ := hbundled.clm_apply
      (contDiffAt_const (c := Pi.single j (if imag then Complex.I else (1 : ℂ))))
    simpa only [complexIndependentJet] using happ

private theorem jet_differentiableAt_local {d : ℕ} (F : ComplexSpace d → ℂ)
    (w : List (ComplexDerivativeSlot d)) (s : Set (ComplexSpace d))
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F s) (hs : IsOpen s)
    (y : ComplexSpace d) (hy : y ∈ s) :
    DifferentiableAt ℝ (fun x => complexIndependentJet w F x) y := by
  have hAt : ContDiffAt ℝ (⊤ : ℕ∞) F y := hF.contDiffAt (hs.mem_nhds hy)
  exact (jet_contDiffAt_local F w y hAt).differentiableAt (by simp)

private theorem jetBound_exp_sublist {d : ℕ} {h : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U) {x : ComplexSpace d} (hx : x ∈ U)
    {N : ℕ} {A : ℝ} (hA : 1 ≤ A) (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ N)
    (hhA : ∀ u, u.Sublist w → ‖complexIndependentJet u h x‖ ≤ A) :
    ‖complexIndependentJet w (fun y => Complex.exp (h y)) x‖ ≤
      (N.factorial : ℝ) * A ^ N * ‖Complex.exp (h x)‖ := by
  have hdiff : ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u h) y :=
    fun u y hy => jet_differentiableAt_local h u U hh hU y hy
  have htermsNat : (expJetForm w).length ≤ N.factorial :=
    (expJetForm_length_le_factorial w).trans (Nat.factorial_le hw)
  have hterms : ((expJetForm w).length : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast htermsNat
  have hterm : ∀ p ∈ expJetForm w,
      ‖p.1‖ * ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod) ≤ A ^ N := by
    intro p hp
    rcases p with ⟨c, us⟩
    have hc : c = 1 := expJetForm_coeff_one_local w (c, us) hp
    have hprod : (us.map fun u => ‖complexIndependentJet u h x‖).prod ≤ A ^ us.length := by
      simpa using (list_prod_le_pow_of_bound (A := A)
        (us.map fun u => ‖complexIndependentJet u h x‖) (by linarith) (by
        intro b hb
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hb
        exact norm_nonneg (complexIndependentJet u h x)) (by
        intro b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        exact hhA u (expJetForm_mem_sublist w (c, us) hp u hu)))
    have hpieces : us.length ≤ w.length := expJetForm_piece_count_local w (c, us) hp
    have hpow : A ^ us.length ≤ A ^ N :=
      pow_le_pow_right₀ (by linarith) (hpieces.trans hw)
    rw [hc, norm_one, one_mul]
    exact hprod.trans hpow
  have hsum :
      ((expJetForm w).map fun p =>
        ‖p.1‖ * ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod)).sum
        ≤ (N.factorial : ℝ) * A ^ N := by
    calc
      _ ≤ ((expJetForm w).map fun _ => A ^ N).sum :=
        list_sum_le_sum_map _ _ _ hterm
      _ = ((expJetForm w).length : ℝ) * A ^ N :=
        list_sum_map_const _ _
      _ ≤ (N.factorial : ℝ) * A ^ N :=
        mul_le_mul_of_nonneg_right hterms (by positivity)
  have hEval :
      ‖expJetEval (expJetForm w) h x‖ ≤ (N.factorial : ℝ) * A ^ N := by
    calc
      ‖expJetEval (expJetForm w) h x‖ ≤
          ((expJetForm w).map fun p => ‖p.1‖ *
            ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod)).sum := by
        unfold expJetEval
        calc
          ‖((expJetForm w).map fun (c, us) =>
              c * ((us.map fun u => complexIndependentJet u h x).prod)).sum‖
              ≤ ((expJetForm w).map fun (c, us) =>
                  ‖c * ((us.map fun u => complexIndependentJet u h x).prod)‖).sum :=
                norm_list_sum_le_map _ _
          _ ≤ ((expJetForm w).map fun (c, us) =>
                ‖c‖ * ((us.map fun u => ‖complexIndependentJet u h x‖).prod)).sum := by
              apply list_sum_le_sum_map
              intro p _
              cases p with
              | mk c us =>
                change ‖c * ((us.map fun u => complexIndependentJet u h x).prod)‖ ≤
                  ‖c‖ * ((us.map fun u => ‖complexIndependentJet u h x‖).prod)
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (norm_list_prod_le_local us
                  (fun u => complexIndependentJet u h x)) (norm_nonneg _)
      _ ≤ (N.factorial : ℝ) * A ^ N := hsum
  calc
    ‖complexIndependentJet w (fun y => Complex.exp (h y)) x‖ =
        ‖expJetEval (expJetForm w) h x * Complex.exp (h x)‖ := by
          rw [expJetForm_correct w h U hU hdiff x hx]
    _ = ‖expJetEval (expJetForm w) h x‖ * ‖Complex.exp (h x)‖ := norm_mul _ _
    _ ≤ ((N.factorial : ℝ) * A ^ N) * ‖Complex.exp (h x)‖ :=
      mul_le_mul_of_nonneg_right hEval (norm_nonneg _)

private theorem belowSide_reference_le_scale {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).belowSide) {c : ℝ} (hc : G.constant ≤ c)
    (hρ : 5040 * c ≤ P.referenceLog j z.re) :
    P.referenceLog j z.re ≤ ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hji : j ≤ i := le_of_lt (Finset.mem_filter.mp hi).2
    have hret := G.retained_buffer sign j i z hji hdom
    have hlogi : 1 < P.referenceLog i z.re := G.reference_positive sign j i z.re hdom.1
    have hsc : 0 < P.scale i z.re := Real.exp_pos _
    have hden : 0 < (1 + P.referenceLog i z.re) ^ G.bufferPower := by positivity
    exact (div_pos hsc hden).le.trans hret
  have hW : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re := mul_nonneg G.sideWeight_positive.le hsum
  set f := P.referenceLog j z.re
  have hf1 : 1 < f := G.reference_positive sign j j z.re hdom.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hc0 := G.constant_positive
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hrpow : Real.rpow f (G.sidePower + 1) ≤ f ^ 5 := by
    have h5 : Real.rpow f (5 : ℝ) = f ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast f 5
    rw [← h5]
    exact Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [G.sidePower_upper])
  have hrpow_pos : 0 < Real.rpow f (G.sidePower + 1) := Real.rpow_pos_of_pos hf0 _
  have hmain : P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by linarith
  have hscale : P.scale j z.re = Real.exp f := rfl
  have hexp7 : f ^ 7 / 5040 ≤ Real.exp f := by
    have := Real.pow_div_factorial_le_exp f hf0.le 7
    simpa [Nat.factorial] using this
  have hcf : c * f ^ 6 ≤ f ^ 7 / 5040 := by
    have : f ^ 7 / 5040 = (f / 5040) * f ^ 6 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by norm_num)]; linarith) (by positivity)
  calc f = (c * f ^ 6) / (c * f ^ 5) := by field_simp
    _ ≤ Real.exp f / (c * f ^ 5) :=
        div_le_div_of_nonneg_right (hcf.trans hexp7) (by positivity)
    _ ≤ Real.exp f / (G.constant * Real.rpow f (G.sidePower + 1)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hc0 hrpow_pos)
          (mul_le_mul hc hrpow hrpow_pos.le hcpos.le)
    _ ≤ _ := by rw [← hscale]; exact hmain

private theorem room_im_le_one {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (G.room sign j).domain) {c : ℝ} (hc : G.constant ≤ c)
    (hρ : c ^ 2 ≤ P.referenceLog j z.re) : |z.im| ≤ 1 := by
  have hc0 := G.constant_positive
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hw := G.angular_width sign j z hz
  have hrate := (G.real_rate_bounds sign j j z.re hz.1).1
  have hrpos := G.rates_positive sign j z.re hz.1
  have hcc : G.constant ≤ P.rate j z.re := by
    have h1 : G.constant * G.constant ≤ P.referenceLog j z.re := by
      calc G.constant * G.constant ≤ c * c := mul_le_mul hc hc hc0.le hcpos.le
        _ = c ^ 2 := by ring
        _ ≤ _ := hρ
    rw [div_le_iff₀ hc0] at hrate
    nlinarith
  calc |z.im| ≤ G.constant / P.rate j z.re := hw
    _ ≤ G.constant / G.constant := div_le_div_of_nonneg_left hc0.le hc0 hcc
    _ = 1 := div_self hc0.ne'

private theorem room_im_le_sq {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (G.room sign j).domain) : |z.im| ≤ G.constant ^ 2 := by
  have hc0 := G.constant_positive
  have hw := G.angular_width sign j z hz
  have hrate := (G.real_rate_bounds sign j j z.re hz.1).1
  have hrpos := G.rates_positive sign j z.re hz.1
  have hlog := G.reference_positive sign j j z.re hz.1
  have hcc : 1 / G.constant ≤ P.rate j z.re := by
    rw [div_le_iff₀ hc0] at hrate
    rw [div_le_iff₀ hc0]
    linarith
  calc |z.im| ≤ G.constant / P.rate j z.re := hw
    _ ≤ G.constant / (1 / G.constant) := div_le_div_of_nonneg_left hc0.le (by positivity) hcc
    _ = G.constant ^ 2 := by field_simp

private theorem controlled_background_reference_jet_bound {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j r : Fin m) {a : ℕ} (ha : a ≤ R.taylorOrder + 1)
    {u : ℝ} (hu : (A.test i).geometry.commonStart < u) :
    ‖realJet a (A.backgroundControl i sign j r).reference u‖ ≤ A.commonBound := by
  let root : Fin m := ⟨0, by have := j.isLt; omega⟩
  have hrootstart : ((A.test i).geometry.room sign root).start < u := by
    rw [(A.test i).geometry.common_start]; exact hu
  have hroot := (A.test i).geometry.root_ray root rfl sign u hrootstart
  have hdomain := A.background_domain i sign root r
    ⟨hroot, (A.test i).cut_le_re_of_mem_room hroot⟩
  have heq : (A.backgroundControl i sign j r).reference =
      (A.backgroundControl i sign root r).reference := by
    funext v
    rw [A.background_reference, A.background_reference]
  rw [heq]
  exact ((A.backgroundControl i sign root r).real_jet_bound a ha u ⟨0, by simpa using hdomain⟩).trans
    (A.background_bound i sign root r)

private theorem norm_band_background_sub_realTaylor {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (j r : Fin m) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
    ‖((A.test i).geometry.determination sign j).background z r -
      realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u r : ℂ)) z.re z.im‖ ≤
        A.commonBound * |z.im| ^ (R.taylorOrder + 1) := by
  let B := A.backgroundControl i sign j r
  have hdom : z ∈ B.domain :=
    A.background_domain i sign j r ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩
  have hsplit : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have hcomparison := B.comparison 0 (Nat.zero_le _) z.re z.im (by rwa [hsplit])
  have herror : ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      B.constant * |z.im| ^ (R.taylorOrder + 1) := by
    simpa only [realJet, Function.iterate_zero, id_eq, Nat.sub_zero, hsplit] using hcomparison
  have href : B.reference = fun u => ((A.test i).path.referenceBackground u r : ℂ) := by
    funext u
    exact A.background_reference i sign j r u
  have hvalue : B.value z = ((A.test i).geometry.determination sign j).background z r :=
    A.background_value i sign j r hz
  rw [← hvalue, ← href]
  exact herror.trans (mul_le_mul_of_nonneg_right (A.background_bound i sign j r) (by positivity))

private theorem norm_band_background_le {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool)
    (j r : Fin m) {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hv : |z.im| ≤ 1) :
    ‖((A.test i).geometry.determination sign j).background z r‖ ≤
      (R.taylorOrder + 2 : ℝ) * A.commonBound := by
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hA := A.commonBound_positive
  let reference : ℝ → ℂ := fun u => ((A.test i).path.referenceBackground u r : ℂ)
  have href : (A.backgroundControl i sign j r).reference = reference := by
    funext u
    exact A.background_reference i sign j r u
  have hjet (h : ℕ) (hh : h ≤ R.taylorOrder) : ‖realJet h reference z.re‖ ≤ A.commonBound := by
    rw [← href]
    exact controlled_background_reference_jet_bound A i sign j r (by omega) hu
  have hbg := norm_band_background_sub_realTaylor A i sign j r hz
  have hpow : |z.im| ^ (R.taylorOrder + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hv
  have htaylor : ‖realTaylor R.taylorOrder reference z.re z.im‖ ≤
      (R.taylorOrder + 1 : ℝ) * A.commonBound := by
    unfold realTaylor
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ h ∈ Finset.range (R.taylorOrder + 1),
        ‖(Complex.I * (z.im : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference z.re‖ ≤
          A.commonBound := by
      intro h hh
      have hh' : h ≤ R.taylorOrder := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      have h1 : |z.im| ^ h ≤ 1 := pow_le_one₀ (abs_nonneg _) hv
      have h2 : (1 : ℝ) ≤ h.factorial := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero h)
      have h3 : |z.im| ^ h / (h.factorial : ℝ) ≤ 1 :=
        (div_le_one (by linarith)).mpr (h1.trans h2)
      calc |z.im| ^ h / (h.factorial : ℝ) * ‖realJet h reference z.re‖
          ≤ 1 * A.commonBound := mul_le_mul h3 (hjet h hh') (norm_nonneg _) zero_le_one
        _ = A.commonBound := one_mul _
    refine (Finset.sum_le_sum hterm).trans ?_
    simp
  calc ‖((A.test i).geometry.determination sign j).background z r‖
      ≤ ‖((A.test i).geometry.determination sign j).background z r -
          realTaylor R.taylorOrder reference z.re z.im‖ +
        ‖realTaylor R.taylorOrder reference z.re z.im‖ := norm_le_norm_sub_add _ _
    _ ≤ A.commonBound * 1 + (R.taylorOrder + 1 : ℝ) * A.commonBound :=
        add_le_add (hbg.trans (mul_le_mul_of_nonneg_left hpow hA.le)) htaylor
    _ = (R.taylorOrder + 2 : ℝ) * A.commonBound := by ring

private theorem norm_band_background_le_room {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool)
    (j r : Fin m) {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
    ‖((A.test i).geometry.determination sign j).background z r‖ ≤
      (R.taylorOrder + 2 : ℝ) * A.commonBound * (1 + A.commonBound ^ 2) ^ (R.taylorOrder + 1) := by
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hA := A.commonBound_positive
  set M : ℝ := 1 + A.commonBound ^ 2
  have hM1 : 1 ≤ M := by nlinarith
  have hv : |z.im| ≤ M := by
    have h1 := room_im_le_sq (A.test i).geometry hz
    have h2 := A.geometry_bound i
    have h3 : (A.test i).geometry.constant ^ 2 ≤ A.commonBound ^ 2 :=
      pow_le_pow_left₀ (A.test i).geometry.constant_positive.le h2 2
    linarith
  let reference : ℝ → ℂ := fun u => ((A.test i).path.referenceBackground u r : ℂ)
  have href : (A.backgroundControl i sign j r).reference = reference := by
    funext u
    exact A.background_reference i sign j r u
  have hjet (h : ℕ) (hh : h ≤ R.taylorOrder) : ‖realJet h reference z.re‖ ≤ A.commonBound := by
    rw [← href]
    exact controlled_background_reference_jet_bound A i sign j r (by omega) hu
  have hbg := norm_band_background_sub_realTaylor A i sign j r hz
  have hpowM : ∀ h ≤ R.taylorOrder + 1, |z.im| ^ h ≤ M ^ (R.taylorOrder + 1) := fun h hh =>
    (pow_le_pow_left₀ (abs_nonneg _) hv h).trans (pow_le_pow_right₀ hM1 hh)
  have htaylor : ‖realTaylor R.taylorOrder reference z.re z.im‖ ≤
      (R.taylorOrder + 1 : ℝ) * (A.commonBound * M ^ (R.taylorOrder + 1)) := by
    unfold realTaylor
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ h ∈ Finset.range (R.taylorOrder + 1),
        ‖(Complex.I * (z.im : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference z.re‖ ≤
          A.commonBound * M ^ (R.taylorOrder + 1) := by
      intro h hh
      have hh' : h ≤ R.taylorOrder := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      have h1 := hpowM h (by omega)
      have h2 : (1 : ℝ) ≤ h.factorial := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero h)
      have h3 : |z.im| ^ h / (h.factorial : ℝ) ≤ M ^ (R.taylorOrder + 1) :=
        (div_le_self (by positivity) h2).trans h1
      calc |z.im| ^ h / (h.factorial : ℝ) * ‖realJet h reference z.re‖
          ≤ M ^ (R.taylorOrder + 1) * A.commonBound :=
            mul_le_mul h3 (hjet h hh') (norm_nonneg _) (by positivity)
        _ = A.commonBound * M ^ (R.taylorOrder + 1) := mul_comm _ _
    refine (Finset.sum_le_sum hterm).trans ?_
    simp
  have hrem : A.commonBound * |z.im| ^ (R.taylorOrder + 1) ≤
      A.commonBound * M ^ (R.taylorOrder + 1) :=
    mul_le_mul_of_nonneg_left (hpowM _ le_rfl) hA.le
  calc ‖((A.test i).geometry.determination sign j).background z r‖
      ≤ ‖((A.test i).geometry.determination sign j).background z r -
          realTaylor R.taylorOrder reference z.re z.im‖ +
        ‖realTaylor R.taylorOrder reference z.re z.im‖ := norm_le_norm_sub_add _ _
    _ ≤ A.commonBound * M ^ (R.taylorOrder + 1) +
        (R.taylorOrder + 1 : ℝ) * (A.commonBound * M ^ (R.taylorOrder + 1)) :=
        add_le_add (hbg.trans hrem) htaylor
    _ = (R.taylorOrder + 2 : ℝ) * A.commonBound * M ^ (R.taylorOrder + 1) := by ring

private def wordBound (R : PacketRequest m n k b) : ℕ :=
  R.derivatives.sup List.length

/-- The word bound reads only the words. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
private theorem wordBound_sameShape {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    wordBound L = wordBound L' := by
  unfold PacketRequest.SameGrowthShape at h
  unfold wordBound
  rw [h.2.2.2]

/-- The last background exponential demand of requests of the same shape have the same shape. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
private theorem lastExpDemand_sameShape (C : PacketCore Tag F n b) (p l : Fin m)
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    (lastExpDemand C p l L).SameGrowthShape (lastExpDemand C p l L') := by
  unfold PacketRequest.SameGrowthShape at h ⊢
  obtain ⟨hl, hu, ht, hd⟩ := h
  have hextra : lastExpExtraUses C p l L = lastExpExtraUses C p l L' := by
    unfold lastExpExtraUses
    rw [hu, ht]
  unfold lastExpDemand
  refine ⟨?_, ?_, ?_, hd⟩
  · dsimp only
    rw [hl]
  · dsimp only
    rw [hu, hextra]
  · dsimp only
    rw [ht]

private lemma length_le_wordBound {R : PacketRequest m n k b}
    {w : List (ComplexDerivativeSlot (n + k))} (hw : w ∈ R.derivatives) :
    w.length ≤ wordBound R :=
  Finset.le_sup (f := List.length) hw

private def expBackgroundGrowthConst (N : ℕ) (K : ℝ) : ℝ :=
  Real.log (N.factorial : ℝ) + (N : ℝ) * |K| + 1

private theorem expBackgroundGrowthConst_nonneg (N : ℕ) (K : ℝ) :
    0 ≤ expBackgroundGrowthConst N K := by
  unfold expBackgroundGrowthConst
  have hfact : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hlog : 0 ≤ Real.log (N.factorial : ℝ) := Real.log_nonneg hfact
  have hmul : 0 ≤ (N : ℝ) * |K| := mul_nonneg (Nat.cast_nonneg N) (abs_nonneg K)
  linarith [hlog, hmul]

private theorem logPlusNorm_le_factorial_exp {N : ℕ} {B : ℝ} {z : ℂ}
    (hB : 0 ≤ B) (hz : ‖z‖ ≤ (N.factorial : ℝ) * Real.exp B) :
    logPlusNorm z ≤ Real.log (N.factorial : ℝ) + B := by
  have hfact : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hpos : 0 < (N.factorial : ℝ) := by positivity
  have hexp : 0 < Real.exp B := Real.exp_pos _
  have hC : (1 : ℝ) ≤ (N.factorial : ℝ) * Real.exp B :=
    one_le_mul_of_one_le_of_one_le hfact (Real.one_le_exp hB)
  unfold logPlusNorm
  have hmax : max 1 ‖z‖ ≤ (N.factorial : ℝ) * Real.exp B := max_le hC hz
  calc Real.log (max 1 ‖z‖)
      ≤ Real.log ((N.factorial : ℝ) * Real.exp B) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
    _ = Real.log (N.factorial : ℝ) + B := by
        rw [Real.log_mul (ne_of_gt hpos) (ne_of_gt hexp), Real.log_exp]

private lemma norm_le_exp_of_logPlusNorm {z : ℂ} {B : ℝ} (h : logPlusNorm z ≤ B) :
    ‖z‖ ≤ Real.exp B := by
  calc ‖z‖ ≤ Real.exp (logPlusNorm z) := by
        rw [logPlusNorm, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
        exact le_max_right _ _
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem expBackground_background_le_scale (l : Fin m)
    {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (a : ι) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ ((A.test a).geometry.room sign j).belowSide)
    (hlog : 5040 * A.commonBound + A.commonBound ^ 2 +
        ((W.taylorOrder + 2 : ℝ) * A.commonBound) + 1 ≤
      (A.test a).path.referenceLog j z.re) :
    1 ≤ (((A.test a).geometry.determination sign j).scale j z).re ∧
      ‖((A.test a).geometry.determination sign j).background z l‖ ≤
        (((A.test a).geometry.determination sign j).scale j z).re := by
  have hc := A.geometry_bound a
  have hc0 := A.commonBound_positive
  set ρ := (A.test a).path.referenceLog j z.re
  set Y := (((A.test a).geometry.determination sign j).scale j z).re
  have hρ5040 : 5040 * A.commonBound ≤ ρ := by nlinarith [sq_nonneg A.commonBound]
  have hρsq : A.commonBound ^ 2 ≤ ρ := by nlinarith [hc0]
  have horder : (W.taylorOrder + 2 : ℝ) * A.commonBound ≤ ρ := by
    nlinarith [sq_nonneg A.commonBound]
  have hre := belowSide_reference_le_scale (A.test a).geometry hz hc hρ5040
  have him := room_im_le_one (A.test a).geometry hz.1 hc hρsq
  have hb := norm_band_background_le A a sign j l hz.1 him
  have h1 : (1 : ℝ) ≤ ρ := by nlinarith [hc0, sq_nonneg A.commonBound]
  exact ⟨h1.trans hre, hb.trans (horder.trans hre)⟩

private theorem expBackground_point_logPlusNorm_le (C : PacketCore Tag F n b) (p l : Fin m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (sign : Bool) {z : ℂ} (hz : z ∈ (T.geometry.room sign p).domain)
    (word : List (ComplexDerivativeSlot (n + k))) {N : ℕ} (hw : word.length ≤ N)
    {K Y hexc : ℝ} (hY1 : 1 ≤ Y) (hexc0 : 0 ≤ hexc)
    (hjets : ∀ v : List (ComplexDerivativeSlot (n + k)), v.Sublist word →
      logPlusNorm ((E.backgroundRaw l sign ⟨p.castSucc, 0⟩).jet v z) ≤ |K| * Y + |K| * hexc)
    (hval : ‖(T.geometry.determination sign p).background z l‖ ≤ Y) :
    logPlusNorm (complexIndependentJet word
        (repValue (liftedExp (C.background sign p l)) (E.lift sign p) (T.input z))
        (T.input z)) ≤
      expBackgroundGrowthConst N K * Y + expBackgroundGrowthConst N K * hexc := by
  classical
  let g := C.background sign p l
  obtain ⟨_W, r, _hW, hzW, htag, hloc⟩ := (E.background sign p l).locally_represented z hz
  have hx : T.input z ∈ g.domain r := (hloc z ⟨hzW, hz⟩).1
  have htag' : (liftedExp g).tag r = E.lift sign p := htag.trans (E.background_lift sign p l)
  have hjet : complexIndependentJet word
        (repValue (liftedExp g) (E.lift sign p) (T.input z)) (T.input z) =
      complexIndependentJet word (fun y => Complex.exp (g.value r y)) (T.input z) :=
    repValue_jet_of_representative (liftedExp g) ⟨r, hx, htag'⟩ word
  rw [hjet]
  set Gbg : ℝ := |K| * Y + |K| * hexc with hGbgEq
  have hGbg0 : 0 ≤ Gbg := by rw [hGbgEq]; positivity
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (g.value r) (g.domain r) := g.smooth r
  have hJB : ∀ v, v.Sublist word →
      ‖complexIndependentJet v (g.value r) (T.input z)‖ ≤ Real.exp Gbg := by
    intro v hv
    have hraw : logPlusNorm ((E.backgroundRaw l sign ⟨p.castSucc, 0⟩).jet v z) ≤ Gbg := hjets v hv
    have heq : complexIndependentJet v (g.value r) (T.input z) =
        (E.backgroundRaw l sign ⟨p.castSucc, 0⟩).jet v z :=
      ((hloc z ⟨hzW, hz⟩).2 v).symm.trans (E.background_zero_value l sign p v z hz).symm
    rw [heq]
    exact norm_le_exp_of_logPlusNorm hraw
  have hExp := jetBound_exp_sublist (g.domain_open r) hSmooth hx
    (Real.one_le_exp hGbg0) word hw hJB
  have hval' : ‖g.value r (T.input z)‖ ≤ Y := by
    have heq := (hloc z ⟨hzW, hz⟩).2 []
    have hfun : g.value r (T.input z) = (E.background sign p l).jet [] z := heq.symm
    rw [hfun, E.background_identity sign p l z hz]
    exact hval
  have hexp : ‖Complex.exp (g.value r (T.input z))‖ ≤ Real.exp Y := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr
      ((le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans hval')
  have hnorm : ‖complexIndependentJet word (fun y => Complex.exp (g.value r y))
      (T.input z)‖ ≤ (N.factorial : ℝ) * Real.exp ((N : ℝ) * Gbg + Y) := by
    have hpow : (Real.exp Gbg) ^ N = Real.exp ((N : ℝ) * Gbg) :=
      (Real.exp_nat_mul Gbg N).symm
    calc
      ‖complexIndependentJet word (fun y => Complex.exp (g.value r y))
          (T.input z)‖
        ≤ (N.factorial : ℝ) * (Real.exp Gbg) ^ N *
            ‖Complex.exp (g.value r (T.input z))‖ := hExp
      _ = (N.factorial : ℝ) * Real.exp ((N : ℝ) * Gbg) *
            ‖Complex.exp (g.value r (T.input z))‖ := by rw [hpow]
      _ ≤ (N.factorial : ℝ) * Real.exp ((N : ℝ) * Gbg) * Real.exp Y :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (N.factorial : ℝ) * (Real.exp ((N : ℝ) * Gbg) * Real.exp Y) := by rw [mul_assoc]
      _ = (N.factorial : ℝ) * Real.exp ((N : ℝ) * Gbg + Y) := by rw [← Real.exp_add]
  have hB : 0 ≤ (N : ℝ) * Gbg + Y := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [hGbg0, hY1, hN]
  have hlog := logPlusNorm_le_factorial_exp hB hnorm
  refine hlog.trans ?_
  have hfact : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hlog0 : 0 ≤ Real.log (N.factorial : ℝ) := Real.log_nonneg hfact
  rw [hGbgEq]
  unfold expBackgroundGrowthConst
  set L0 : ℝ := Real.log (N.factorial : ℝ)
  have hnonneg : 0 ≤ L0 * (Y - 1) + (L0 + 1) * hexc := by
    have hY : 0 ≤ Y - 1 := sub_nonneg.mpr hY1
    exact add_nonneg (mul_nonneg hlog0 hY) (mul_nonneg (add_nonneg hlog0 zero_le_one) hexc0)
  have hEq : L0 + ((N : ℝ) * (|K| * Y + |K| * hexc) + Y) + (L0 * (Y - 1) + (L0 + 1) * hexc) =
      (L0 + (N : ℝ) * |K| + 1) * Y + (L0 + (N : ℝ) * |K| + 1) * hexc := by ring
  linarith [hnonneg, hEq]

private theorem exceptional_nonneg {P : FreePath F} (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem enteringExceptional_nonneg {P : FreePath F} (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonneg _
  · exact le_rfl

private lemma lastExpRootUse (C : PacketCore Tag F n b) (p l : Fin m)
    (L : PacketRequest m n k b) (sign : Bool) :
    (⟨sign, ⟨p.castSucc, 0⟩, some l, p, .band⟩ : PacketDomainUse m) ∈
      (lastExpDemand C p l L).domainUses := by
  apply List.mem_append_right
  unfold lastExpExtraUses
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  exact List.mem_map.mpr ⟨sign, by cases sign <;> simp, rfl⟩

private lemma requestedBackgroundLabel_lastExpDemand (C : PacketCore Tag F n b) (p l : Fin m)
    (L : PacketRequest m n k b) (sign : Bool) :
    RequestedBackgroundLabel (lastExpDemand C p l L) sign p 0 l :=
  ⟨_, lastExpRootUse C p l L sign, rfl, rfl, rfl, Or.inl rfl⟩

/-- All subwords of the root jet use the actual background occurrence
on its own band, on the same column or exceptional entering collar.
Source: 03-separation.tex:149–172 and 04-calculus.tex:46–77,95–109,141–158,315–354. -/
private theorem lastExpColumn (C : PacketCore Tag F n b) (p : Fin m) (hp0 : 0 < p.val)
    (hlast : p.val + 1 = m) (l : Fin m) (R : PacketRequest m n k b)
    (W : PacketRequest m n k b) (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι) (a : ι) (E : PacketEvaluation C (A.test a))
    {H H₀ : RateThreshold m} {K u : ℝ} (col : SafeColumn E H₀ K u)
    (ready : ∀ t, H.Ready (A.test a).path t → H₀.Ready (A.test a).path t)
    (large : ∀ j t, H.Ready (A.test a).path t →
      5040 * A.commonBound + A.commonBound ^ 2 +
        ((W.taylorOrder + 2 : ℝ) * A.commonBound) + 1 ≤ (A.test a).path.referenceLog j t) :
    TailColumnBound (lastExpEval C p hp0 hlast l R W hW (A.test a) E)
      H (expBackgroundGrowthConst (wordBound R) K) u := by
  intro sign j α word hw z hz point
  have below : z ∈ ((A.test a).geometry.room sign j).belowSide :=
    (A.test a).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test a) E).room sign j .band hz.1.1
  have geom := expBackground_background_le_scale l A a sign j below (large j z.re hz.1.2.2)
  change logPlusNorm ((lastExpEvalRaw C p l E sign ⟨j.castSucc, α⟩).jet word z) ≤ _
  by_cases root : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
  · have eq : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst root)
    subst j
    rw [root, lastExpEvalRaw_root_jet]
    have mem := hW.2.2.2.1 _ (lastExpRootUse C p l R sign)
    have listed : RequestedBackgroundLabel W sign p 0 l := ⟨_, mem, rfl, rfl, rfl, Or.inl rfl⟩
    have used : (A.test a).BackgroundDemandAt W l sign ⟨p.castSucc, 0⟩ z :=
      ⟨_, mem, rfl, rfl, rfl, Or.inl rfl, below⟩
    have time : (A.test a).InWindow H₀ z.re :=
      ⟨(sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 (A.test a).workingAnchor).trans hz.1.2.1,
        ready _ hz.1.2.2⟩
    have jets := expBackground_point_logPlusNorm_le C p l E sign below.1 word
      (length_le_wordBound (R := R) hw) (K := K) (hexc := 0) geom.1 le_rfl
      (fun v hv => by
        have h := columnPoint_background col sign p 0 l listed v
          (hW.2.2.1 (R.derivatives_sublist word hw v hv)) below time used point
        rw [mul_zero, add_zero]
        exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (zero_le_one.trans geom.1)))
      geom.2
    simpa only [mul_zero, add_zero] using jets
  · rw [lastExpEvalRaw_band_other_jet C p l E sign j α root word z,
      show logPlusNorm (0 : ℂ) = 0 by simp [logPlusNorm]]
    exact mul_nonneg (expBackgroundGrowthConst_nonneg _ _) (zero_le_one.trans geom.1)

private theorem lastExpGrowth (C : PacketCore Tag F n b) (p : Fin m) (hp0 : 0 < p.val)
    (hlast : p.val + 1 = m) (l : Fin m) (R : PacketRequest m n k b)
    (W : PacketRequest m n k b) (hW : (lastExpDemand C p l R).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (L : PacketRequest m n k b) (K : ℝ)
    (hK : PacketLabelGrowth A E (lastExpDemand C p l L) K) :
    TailLabelGrowth L (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l) A
      (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a))
      (expBackgroundGrowthConst (wordBound L) K) := by
  obtain ⟨H₀, hH₀, hg⟩ := hK
  have hreq : ∀ sign, RequestedBackgroundLabel (lastExpDemand C p l L) sign p 0 l :=
    requestedBackgroundLabel_lastExpDemand C p l L
  have hzero : logPlusNorm (0 : ℂ) = 0 := by
    unfold logPlusNorm
    simp
  set start : ℝ := 5040 * A.commonBound + A.commonBound ^ 2 +
    ((W.taylorOrder + 2 : ℝ) * A.commonBound) + 1
  refine ⟨⟨H₀.comparisons ++ (List.finRange m).map fun j => (RateExpression.logarithm j, start)⟩,
    ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons j
      exact ⟨t, ht, hte.symm⟩
  · intro a sign j α word hw z hall
    have hz : z ∈ ((A.test a).geometry.room sign j).belowSide :=
      (A.test a).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)).room sign j .band hall.1.1
    have hr := hall.1.2.2
    have hr₀ : H₀.Ready (A.test a).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hlog : start ≤ (A.test a).path.referenceLog j z.re :=
      hr _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    have hgeom := expBackground_background_le_scale l A a sign j hz hlog
    set Y := (((A.test a).geometry.determination sign j).scale j z).re
    set e := (A.test a).path.enteringExceptional j
    have he0 : 0 ≤ e := enteringExceptional_nonneg j
    by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
    · have hj : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst hlab)
      subst hj
      change logPlusNorm ((lastExpEvalRaw C j l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
      rw [hlab, lastExpEvalRaw_root_jet]
      exact expBackground_point_logPlusNorm_le C j l (E a) sign
        (BandRoom.belowSide_subset_domain _ hz) word (length_le_wordBound hw) hgeom.1 he0
        (fun v hv => by
          have hvmem : v ∈ (lastExpDemand C j l L).derivatives :=
            L.derivatives_sublist word hw v hv
          have hgrow := hg.background_raw_growth a sign j (0 : Space j.val) l (hreq sign) v
            hvmem z hz
              ⟨(sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 (A.test a).workingAnchor).trans hall.1.2.1, hr₀⟩
              ⟨_, lastExpRootUse C j l L sign, rfl, rfl, rfl, Or.inl rfl, hz⟩
          have hKY : K * Y ≤ |K| * Y :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
          have hKe : K * e ≤ |K| * e :=
            mul_le_mul_of_nonneg_right (le_abs_self K) he0
          linarith)
        hgeom.2
    · change logPlusNorm ((lastExpEvalRaw C p l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
      rw [lastExpEvalRaw_band_other_jet C p l (E a) sign j α hlab word z, hzero]
      have hG := expBackgroundGrowthConst_nonneg (wordBound L) K
      exact add_nonneg (mul_nonneg hG (zero_le_one.trans hgeom.1)) (mul_nonneg hG he0)
  · intro a sign j α word hw z hall _
    have hz : z ∈ ((A.test a).geometry.room sign j).fringe :=
      (A.test a).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)).room sign j .fringe hall.1
    have hr := hall.2.2
    have hzbelow := BandRoom.fringe_subset_belowSide _ hz
    have hr₀ : H₀.Ready (A.test a).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hlog : start ≤ (A.test a).path.referenceLog j z.re :=
      hr _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    have hgeom := expBackground_background_le_scale l A a sign j hzbelow hlog
    set Y := (((A.test a).geometry.determination sign j).scale j z).re
    by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
    · have hj : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst hlab)
      subst hj
      change logPlusNorm ((lastExpEvalRaw C j l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
      rw [hlab, lastExpEvalRaw_root_jet]
      refine (expBackground_point_logPlusNorm_le C j l (E a) sign
        (BandRoom.belowSide_subset_domain _ hzbelow) word
        (length_le_wordBound hw) hgeom.1 le_rfl
        (fun v hv => by
          have hvmem : v ∈ (lastExpDemand C j l L).derivatives :=
            L.derivatives_sublist word hw v hv
          have hside := hg.background_raw_side a sign j (0 : Space j.val) l (hreq sign) v
            hvmem z hz
              ⟨(sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 (A.test a).workingAnchor).trans hall.2.1, hr₀⟩
              ⟨_, lastExpRootUse C j l L sign, rfl, rfl, rfl, Or.inl rfl, hzbelow⟩
          have hKY : K * Y ≤ |K| * Y :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
          linarith)
        hgeom.2).trans_eq ?_
      rw [mul_zero, add_zero]
    · change logPlusNorm ((lastExpEvalRaw C p l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
      rw [lastExpEvalRaw_band_other_jet C p l (E a) sign j α hlab word z, hzero]
      exact mul_nonneg (expBackgroundGrowthConst_nonneg (wordBound L) K)
        (zero_le_one.trans hgeom.1)

private def ambientSourceDefect_expBg {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (vIm vRe : V) (input : V → ComplexSpace d) (x : V)
    (f : ComplexSpace d → ℂ) (word : List (ComplexDerivativeSlot d)) : ℂ :=
  fderiv ℝ (fun y => complexIndependentJet word f (input y)) x vIm -
    Complex.I * fderiv ℝ (fun y => complexIndependentJet word f (input y)) x vRe

private structure ExponentialSourceTerm_expBg (d : ℕ) where
  sourceWord : List (ComplexDerivativeSlot d)
  coefficient : ℂ
  factorWords : List (List (ComplexDerivativeSlot d))

private def exponentialSourceForm_expBg {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    List (ExponentialSourceTerm_expBg d) :=
  (expJetForm word).flatMap fun p =>
    { sourceWord := [], coefficient := p.1, factorWords := p.2 } ::
      (List.finRange p.2.length).map fun i =>
        { sourceWord := p.2.get i, coefficient := p.1, factorWords := p.2.eraseIdx i.val }

private def ExponentialSourceTerm_expBg.factor {d : ℕ} (p : ExponentialSourceTerm_expBg d)
    (f : ComplexSpace d → ℂ) (x : ComplexSpace d) : ℂ :=
  p.coefficient * ((p.factorWords.map fun u => complexIndependentJet u f x).prod) *
    Complex.exp (f x)

private def evaluatedAmbientSourceDefect_expBg {d : ℕ} (input : ℂ → ComplexSpace d) (z : ℂ)
    (f : ComplexSpace d → ℂ) (word : List (ComplexDerivativeSlot d)) :
    DefectDirection d → ℂ
  | .independent j => ambientSourceDefect_expBg (Pi.single j Complex.I) (Pi.single j 1)
      (fun x : ComplexSpace d => x) (input z) f word
  | .path => ambientSourceDefect_expBg Complex.I 1 input z f word

private theorem mappedLengthSum_le_expBg {α : Type} (l : List α) (f : α → ℕ) (K : ℕ)
    (h : ∀ a ∈ l, f a ≤ K) : (l.map f).sum ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : f a ≤ K := h a List.mem_cons_self
    have ht : (t.map f).sum ≤ t.length * K :=
      ih fun b hb => h b (List.mem_cons_of_mem a hb)
    calc
      f a + (t.map f).sum ≤ K + t.length * K := Nat.add_le_add ha ht
      _ = (t.length + 1) * K :=
        (Nat.add_comm K (t.length * K)).trans (Nat.succ_mul t.length K).symm

private theorem exponentialSourceForm_expBg_spec {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    (exponentialSourceForm_expBg word).length ≤
      (word.length + 1) * word.length.factorial ∧
    ∀ p ∈ exponentialSourceForm_expBg word,
      p.coefficient = 1 ∧ p.sourceWord.Sublist word ∧
        ∀ u ∈ p.factorWords, u.Sublist word := by
  let block : ℂ × List (List (ComplexDerivativeSlot d)) → List (ExponentialSourceTerm_expBg d) :=
    fun p =>
      { sourceWord := [], coefficient := p.1, factorWords := p.2 } ::
        (List.finRange p.2.length).map fun i =>
          { sourceWord := p.2.get i, coefficient := p.1,
            factorWords := p.2.eraseIdx i.val }
  have hform : exponentialSourceForm_expBg word = (expJetForm word).flatMap block := rfl
  constructor
  · rw [hform, List.length_flatMap]
    have hblock : ∀ p ∈ expJetForm word, (block p).length ≤ word.length + 1 := by
      intro p hp
      have hlen : (block p).length = p.2.length + 1 := by
        simp only [block, List.length_cons, List.length_map, List.length_finRange]
      rw [hlen]
      exact Nat.add_le_add_right (expJetForm_shape word p hp).2 1
    calc
      ((expJetForm word).map fun p => (block p).length).sum ≤
          (expJetForm word).length * (word.length + 1) :=
        mappedLengthSum_le_expBg (expJetForm word) (fun p => (block p).length)
          (word.length + 1) hblock
      _ ≤ word.length.factorial * (word.length + 1) :=
        Nat.mul_le_mul_right (word.length + 1) (expJetForm_length_le_factorial word)
      _ = (word.length + 1) * word.length.factorial := Nat.mul_comm _ _
  · intro q hq
    rw [hform, List.mem_flatMap] at hq
    obtain ⟨p, hp, hq⟩ := hq
    have hshape := expJetForm_shape word p hp
    have hsub := expJetForm_mem_sublist word p hp
    dsimp only [block] at hq
    simp only [List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨i, _, heq⟩
    · exact ⟨hshape.1, List.nil_sublist word, hsub⟩
    · subst heq
      exact ⟨hshape.1, hsub (p.2.get i) (List.get_mem p.2 i),
        fun u hu => hsub u (List.mem_of_mem_eraseIdx hu)⟩

private theorem exponentialSourceForm_expBg_factorWords_length {d : ℕ}
    (w : List (ComplexDerivativeSlot d)) {p : ExponentialSourceTerm_expBg d}
    (hp : p ∈ exponentialSourceForm_expBg w) : p.factorWords.length ≤ w.length := by
  unfold exponentialSourceForm_expBg at hp
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
  have hshape := (expJetForm_shape w q hq).2
  simp only [List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨i, _, rfl⟩
  · exact hshape
  · exact (List.length_eraseIdx_le q.2 i.val).trans hshape

private theorem differentiableAt_mapped_prod_expBg
    {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : List α) (G : α → V → ℂ) (x : V)
    (hG : ∀ a ∈ L, DifferentiableAt ℝ (G a) x) :
    DifferentiableAt ℝ (fun y => (L.map fun a => G a y).prod) x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hfun : (fun y => ((a :: L).map fun b => G b y).prod) =
        fun y => G a y * (L.map fun b => G b y).prod := by
      funext y
      simp [List.prod_cons]
    rw [hfun]
    exact (hG a (by simp)).mul (ih fun b hb => hG b (by simp [hb]))

private theorem fderiv_mapped_prod_expBg
    {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : List α) (G : α → V → ℂ) (x v : V)
    (hG : ∀ a ∈ L, DifferentiableAt ℝ (G a) x) :
    fderiv ℝ (fun y => (L.map fun a => G a y).prod) x v =
      ((List.finRange L.length).map fun i =>
        ((L.eraseIdx i.val).map fun a => G a x).prod *
          fderiv ℝ (G (L.get i)) x v).sum := by
  induction L with
  | nil => simp [fderiv_fun_const]
  | cons a L ih =>
    have ha : DifferentiableAt ℝ (G a) x := hG a (by simp)
    have hL : ∀ b ∈ L, DifferentiableAt ℝ (G b) x := fun b hb => hG b (by simp [hb])
    have hfun : (fun y => ((a :: L).map fun b => G b y).prod) =
        fun y => G a y * (L.map fun b => G b y).prod := by
      funext y
      simp [List.prod_cons]
    rw [hfun, fderiv_fun_mul ha (differentiableAt_mapped_prod_expBg L G x hL)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      List.length_cons, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, Fin.val_zero, List.eraseIdx_zero, List.tail_cons, List.get_eq_getElem,
      Fin.val_succ, List.getElem_cons_zero, List.eraseIdx_cons_succ, List.prod_cons]
    rw [ih hL]
    simp only [List.get_eq_getElem]
    rw [← list_sum_map_mul_left]
    have htail : (((List.finRange L.length).map fun i =>
        G a x * (((L.eraseIdx i.val).map fun a => G a x).prod * fderiv ℝ (G L[i.val]) x v)).sum) =
        (((List.finRange L.length).map fun x_1 =>
          (G a x * ((L.eraseIdx x_1.val).map fun a => G a x).prod) *
            fderiv ℝ (G (a :: L)[x_1.val + 1]) x v).sum) := by
      apply list_sum_congr
      intro i _
      simp only [List.getElem_cons_succ, mul_assoc]
    rw [htail]
    ring

private theorem fderiv_sourceBlock_expBg
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ComplexSpace d → ℂ) (input : V → ComplexSpace d) (x v : V)
    (c : ℂ) (us : List (List (ComplexDerivativeSlot d)))
    (hfac : ∀ u ∈ us, DifferentiableAt ℝ
      (fun y => complexIndependentJet u f (input y)) x)
    (hbase : DifferentiableAt ℝ (fun y => complexIndependentJet [] f (input y)) x) :
    fderiv ℝ (fun y => c * (((us.map fun u => complexIndependentJet u f (input y)).prod) *
        Complex.exp (f (input y)))) x v =
      ((({ sourceWord := [], coefficient := c, factorWords := us } ::
          (List.finRange us.length).map fun i =>
            ({ sourceWord := us.get i, coefficient := c,
                factorWords := us.eraseIdx i.val } : ExponentialSourceTerm_expBg d))).map
          fun p => p.factor f (input x) *
            fderiv ℝ (fun y => complexIndependentJet p.sourceWord f (input y)) x v).sum := by
  set G : List (ComplexDerivativeSlot d) → V → ℂ :=
    fun u y => complexIndependentJet u f (input y)
  set P : V → ℂ := fun y => (us.map fun u => G u y).prod
  have hP : DifferentiableAt ℝ P x := differentiableAt_mapped_prod_expBg us G x hfac
  have hExp : DifferentiableAt ℝ (fun y => Complex.exp (G [] y)) x := hbase.cexp
  have hmul : DifferentiableAt ℝ (fun y => P y * Complex.exp (G [] y)) x := hP.mul hExp
  have hfun : (fun y => c * (((us.map fun u => complexIndependentJet u f (input y)).prod) *
      Complex.exp (f (input y)))) =
      fun y => c * (P y * Complex.exp (G [] y)) := by
    funext y
    rfl
  rw [hfun, fderiv_const_mul hmul c]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_fun_mul hP hExp]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hbase.hasFDerivAt.cexp.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_mapped_prod_expBg us G x v hfac]
  have halg :
      c * (P x * (Complex.exp (G [] x) * fderiv ℝ (G []) x v) +
          Complex.exp (G [] x) *
            ((List.finRange us.length).map fun i =>
              ((us.eraseIdx i.val).map fun u => G u x).prod *
                fderiv ℝ (G (us.get i)) x v).sum) =
        ((c * P x) * Complex.exp (G [] x)) * fderiv ℝ (G []) x v +
          ((List.finRange us.length).map fun i =>
            ((c * ((us.eraseIdx i.val).map fun u => G u x).prod) *
                Complex.exp (G [] x)) *
              fderiv ℝ (G (us.get i)) x v).sum := by
    rw [mul_add]
    congr 1
    · ring
    · rw [← mul_assoc, ← list_sum_map_mul_left]
      apply list_sum_congr
      intro i _
      ring
  rw [halg]
  dsimp only [ExponentialSourceTerm_expBg.factor]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  rfl

private theorem list_sum_defect_combine_expBg
    {α : Type*} (L : List α) (coeff A B : α → ℂ) (c : ℂ) :
    (L.map fun a => coeff a * A a).sum - c * (L.map fun a => coeff a * B a).sum =
      (L.map fun a => coeff a * (A a - c * B a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      coeff a * A a + (L.map fun b => coeff b * A b).sum -
          c * (coeff a * B a + (L.map fun b => coeff b * B b).sum)
        = coeff a * A a + (L.map fun b => coeff b * A b).sum -
            (c * (coeff a * B a) + c * (L.map fun b => coeff b * B b).sum) := by
          rw [mul_add]
      _ = coeff a * A a - c * (coeff a * B a) +
            ((L.map fun b => coeff b * A b).sum -
              c * (L.map fun b => coeff b * B b).sum) := by ring
      _ = coeff a * (A a - c * B a) +
            (L.map fun b => coeff b * (A b - c * B b)).sum := by
          rw [ih]
          ring
      _ = _ := by simp

open Filter in
open scoped Topology in
private theorem ambientSourceDefect_exp_expBg {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (vIm vRe : V) (input : V → ComplexSpace d) (x : V)
    (hx : input x ∈ U) (hinput : DifferentiableAt ℝ input x)
    (word : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect_expBg vIm vRe input x (fun y => Complex.exp (f y)) word =
      ((exponentialSourceForm_expBg word).map fun p =>
        p.factor f (input x) * ambientSourceDefect_expBg vIm vRe input x f p.sourceWord).sum := by
  have hjet : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u f) y := by
    intro u y hy
    exact ((independentJet_smooth hU hf u).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)
  have hcomp : ∀ u, DifferentiableAt ℝ (fun y => complexIndependentJet u f (input y)) x := by
    intro u
    exact DifferentiableAt.comp (f := input) (g := complexIndependentJet u f) (x := x)
      (hjet u (input x) hx) hinput
  have hnear : ∀ᶠ y in 𝓝 x, input y ∈ U :=
    hinput.continuousAt.eventually_mem (hU.mem_nhds hx)
  let summand : ℂ × List (List (ComplexDerivativeSlot d)) → V → ℂ := fun p y =>
    p.1 * (((p.2.map fun u => complexIndependentJet u f (input y)).prod) *
      Complex.exp (f (input y)))
  have heq : (fun y => complexIndependentJet word (fun z => Complex.exp (f z)) (input y)) =ᶠ[𝓝 x]
      fun y => ((expJetForm word).map fun p => summand p y).sum := by
    filter_upwards [hnear] with y hy
    rw [expJetForm_correct word f U hU hjet (input y) hy, expJetEval_mul_exp]
  have hsummand : ∀ p ∈ expJetForm word, DifferentiableAt ℝ (summand p) x := by
    intro p _
    obtain ⟨c, us⟩ := p
    exact ((differentiableAt_mapped_prod_expBg us
      (fun u y => complexIndependentJet u f (input y)) x fun u _ => hcomp u).mul
      (hcomp []).cexp).const_mul c
  have hdir : ∀ v,
      fderiv ℝ (fun y => complexIndependentJet word (fun z => Complex.exp (f z)) (input y)) x v =
        ((exponentialSourceForm_expBg word).map fun p =>
          p.factor f (input x) *
            fderiv ℝ (fun y => complexIndependentJet p.sourceWord f (input y)) x v).sum := by
    intro v
    rw [heq.fderiv_eq, fderiv_mapped_sum_expBg (expJetForm word) summand x v hsummand]
    rw [show exponentialSourceForm_expBg word = (expJetForm word).flatMap (fun p =>
        { sourceWord := [], coefficient := p.1, factorWords := p.2 } ::
          (List.finRange p.2.length).map fun i =>
            { sourceWord := p.2.get i, coefficient := p.1,
              factorWords := p.2.eraseIdx i.val }) from rfl]
    rw [List.map_flatMap, list_sum_flatMap]
    apply list_sum_congr
    intro p _
    obtain ⟨c, us⟩ := p
    simpa [summand] using fderiv_sourceBlock_expBg f input x v c us
      (fun u _ => hcomp u) (hcomp [])
  unfold ambientSourceDefect_expBg
  rw [hdir vIm, hdir vRe]
  simpa [ambientSourceDefect_expBg] using list_sum_defect_combine_expBg
    (exponentialSourceForm_expBg word)
    (fun p => p.factor f (input x))
    (fun p => fderiv ℝ (fun y => complexIndependentJet p.sourceWord f (input y)) x vIm)
    (fun p => fderiv ℝ (fun y => complexIndependentJet p.sourceWord f (input y)) x vRe)
    Complex.I

private theorem input_differentiableAt_room_expBg {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    DifferentiableAt ℝ T.input z :=
  ((PacketTest.input_analyticAt T (T.room_ordinary_range hz).1
    (T.geometry.path_domain sign j hz)).differentiableAt).restrictScalars ℝ

private theorem evaluatedAmbientSourceDefect_exp_expBg {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    {g : ComplexSpace (n + k) → ℂ} {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hx : T.input z ∈ U)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    evaluatedAmbientSourceDefect_expBg T.input z (fun y => Complex.exp (g y)) w dir =
      ((exponentialSourceForm_expBg w).map fun t =>
        t.factor g (T.input z) *
          evaluatedAmbientSourceDefect_expBg T.input z g t.sourceWord dir).sum := by
  cases dir with
  | independent _ =>
    exact ambientSourceDefect_exp_expBg hU hg _ _ (fun x => x) (T.input z) hx differentiableAt_id w
  | path =>
    exact ambientSourceDefect_exp_expBg hU hg _ _ T.input z hx
      (input_differentiableAt_room_expBg T hz) w

private theorem liftedDefect_zeroJet_expBg {g : LiftedFunction Tag (n + k)} {D₀ : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (L : LiftedEvaluation g D₀ input)
    (hjet : ∀ w z, L.jet w z = 0) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (z : ℂ) : liftedDefect L word direction z = 0 := by
  have h : L.jet = fun _ _ => 0 := funext fun w => funext fun z => hjet w z
  have hw : L.jet word = fun _ => 0 := funext fun z => hjet word z
  cases direction with
  | independent _ => simp only [liftedDefect, h]; simp
  | path => simp only [liftedDefect, hw]; simp

open Filter in
open scoped Topology in
private theorem liftedDefect_eq_evaluatedAmbientSourceDefect_expBg {d : ℕ}
    {g₀ : LiftedFunction Tag d} {D₀ : Set ℂ} {input : ℂ → ComplexSpace d}
    (L : LiftedEvaluation g₀ D₀ input) (f : ComplexSpace d → ℂ)
    {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hjet : ∀ w, ∀ z' ∈ U, L.jet w z' = complexIndependentJet w f (input z'))
    (word : List (ComplexDerivativeSlot d)) (dir : DefectDirection d) :
    liftedDefect L word dir z = evaluatedAmbientSourceDefect_expBg input z f word dir := by
  cases dir with
  | independent j =>
    simp only [liftedDefect, evaluatedAmbientSourceDefect_expBg, ambientSourceDefect_expBg]
    rw [hjet ((j, true) :: word) z hz, hjet ((j, false) :: word) z hz]
    rfl
  | path =>
    have heq : L.jet word =ᶠ[𝓝 z] fun z' => complexIndependentJet word f (input z') := by
      filter_upwards [hU.mem_nhds hz] with z' hz'
      exact hjet word z' hz'
    simp only [liftedDefect, evaluatedAmbientSourceDefect_expBg, ambientSourceDefect_expBg,
      heq.fderiv_eq]

private def expSourceCoeff (C : PacketCore Tag F n b) {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (E : PacketEvaluation C T) (sign : Bool) (p l : Fin m)
    (t : ExponentialSourceTerm_expBg (n + k)) (z : ℂ) : ℂ :=
  t.coefficient *
    ((t.factorWords.map fun u => (E.background sign p l).jet u z).prod) *
    Complex.exp ((E.background sign p l).jet [] z)

private theorem bandRoom_domain_open {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hre : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have hsh : Continuous fun z : ℂ => signedHeight sign z :=
    continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const hre).inter
    ((isOpen_lt (B.continuous_lower.comp hre) hsh).inter
      (isOpen_lt hsh (B.continuous_upper.comp hre)))

private theorem exponentialBand_liftedDefect_eq (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (sign : Bool) (word : List (ComplexDerivativeSlot (n + k)))
    (dir : DefectDirection (n + k))
    {g : LiftedFunction Tag (n + k)} {D : Set ℂ} (X : LiftedEvaluation g D T.input)
    (jets : ∀ w y, y ∈ (T.geometry.room sign p).domain →
      X.jet w y = complexIndependentJet w
        (repValue (liftedExp (C.background sign p l)) (E.lift sign p) (T.input y))
        (T.input y)) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign p).domain) :
    liftedDefect X word dir z =
      ((exponentialSourceForm_expBg word).map fun t =>
        expSourceCoeff C E sign p l t z *
          liftedDefect (E.background sign p l) t.sourceWord dir z).sum := by
  obtain ⟨W_loc, r₀, hWopen, hzW, htag, hloc⟩ :=
    (E.background sign p l).locally_represented z hz
  let g : ComplexSpace (n + k) → ℂ := (C.background sign p l).value r₀
  let U_bg : Set (ComplexSpace (n + k)) := (C.background sign p l).domain r₀
  have hU_bg : IsOpen U_bg := (C.background sign p l).domain_open r₀
  have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g U_bg := (C.background sign p l).smooth r₀
  have htag_p : (C.background sign p l).tag r₀ = E.lift sign p :=
    htag.trans (E.background_lift sign p l)
  let U₀ : Set ℂ := W_loc ∩ (T.geometry.room sign p).domain
  have hU₀_open : IsOpen U₀ := hWopen.inter (bandRoom_domain_open (T.geometry.room sign p))
  have hzU₀ : z ∈ U₀ := ⟨hzW, hz⟩
  have hjet_raw : ∀ w, ∀ z' ∈ U₀,
      X.jet w z' =
        complexIndependentJet w (fun y => Complex.exp (g y)) (T.input z') := by
    intro w z' hz'
    rw [jets w z' hz'.2]
    let r_exp : RepresentativeAt (liftedExp (C.background sign p l))
        (E.lift sign p) (T.input z') :=
      ⟨r₀, (hloc z' hz').1, htag_p⟩
    exact repValue_jet_of_representative (liftedExp (C.background sign p l)) r_exp w
  have hjet_bg : ∀ w, ∀ z' ∈ U₀,
      (E.background sign p l).jet w z' = complexIndependentJet w g (T.input z') :=
    fun w z' hz' => (hloc z' hz').2 w
  rw [liftedDefect_eq_evaluatedAmbientSourceDefect_expBg
    X
    (fun y => Complex.exp (g y)) hU₀_open hzU₀ hjet_raw word dir]
  rw [evaluatedAmbientSourceDefect_exp_expBg T hz hU_bg hg_smooth (hloc z hzU₀).1 word dir]
  apply list_sum_congr
  intro t _
  have hfac : t.factor g (T.input z) = expSourceCoeff C E sign p l t z := by
    unfold ExponentialSourceTerm_expBg.factor expSourceCoeff
    have hprod : (t.factorWords.map fun u => complexIndependentJet u g (T.input z)) =
        (t.factorWords.map fun u => (E.background sign p l).jet u z) := by
      apply List.map_congr_left
      intro u _
      exact (hjet_bg u z hzU₀).symm
    have h0 : g (T.input z) = (E.background sign p l).jet [] z :=
      (hjet_bg [] z hzU₀).symm
    rw [hprod, h0]
  rw [hfac, liftedDefect_eq_evaluatedAmbientSourceDefect_expBg (E.background sign p l)
    g hU₀_open hzU₀ hjet_bg t.sourceWord dir]

private theorem retainedFactorLossThreshold_expBg (C : PacketCore Tag F n b)
    {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E)
    (lambda : ℝ) (_hlambda : 0 < lambda) (hlambda1 : lambda < 1)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ (eta c : ℝ) (H : RateThreshold m), 0 < eta ∧ 0 ≤ c ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c H ∧
      ∀ (s : PacketSourceIndex B.toUniformPacketBounds) (z : ℂ),
        z ∈ ((A.test s.member).geometry.room s.sign s.band).domain →
        H.Ready (A.test s.member).path z.re → s.term.value z ≠ 0 →
        K * (eta * s.term.cost z + c + 1) ≤
          (1 - lambda) * s.term.precision * s.term.cost z + K * (c + 1) := by
  have h1ml : 0 < 1 - lambda := sub_pos.mpr hlambda1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let eta := (1 - lambda) * B.sourcePrecision / K
  have hEta : 0 < eta := div_pos (mul_pos h1ml B.sourcePrecision_positive) hKpos
  obtain ⟨c, H, hc, hH, hBase, hB⟩ := sourceLossCut_exists B eta hEta
  refine ⟨eta, c, H, hEta, hc, hH, hB, ?_⟩
  intro s z hz hr hv
  have hBready : B.threshold.Ready (A.test s.member).path z.re :=
    fun e he => hr e (hBase e he)
  have hprec : B.sourcePrecision ≤ s.term.precision :=
    B.source_precision s.member s.sign s.band s.atom s.requested s.word s.word_requested
      s.direction s.index
  have hcost : 0 < s.term.cost z := s.term.cost_positive z hz hBready hv
  have hbase : K * eta ≤ (1 - lambda) * B.sourcePrecision :=
    (le_div_iff₀' hKpos).mp le_rfl
  have hlossPrec : K * eta ≤ (1 - lambda) * s.term.precision :=
    hbase.trans (mul_le_mul_of_nonneg_left hprec h1ml.le)
  calc
    K * (eta * s.term.cost z + c + 1) = K * eta * s.term.cost z + K * (c + 1) := by ring
    _ ≤ (1 - lambda) * s.term.precision * s.term.cost z + K * (c + 1) :=
      add_le_add (mul_le_mul_of_nonneg_right hlossPrec hcost.le) le_rfl

private theorem retainedProduct_expBg (C : PacketCore Tag F n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (s : PacketSource E sign j H) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (_hlam1 : lam ≤ 1) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re → s.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * s.precision * s.cost z + c) :
    ∃ s' : PacketSource E sign j H, s'.mechanism = s.mechanism ∧
      s'.value = (fun z => f z * s.value z) ∧ s'.cost = s.cost ∧ s'.costLower = s.costLower ∧
      s'.precision = lam * s.precision ∧ s'.prefactor = s.prefactor * Real.exp c := by
  refine ⟨{ mechanism := s.mechanism,
             value := fun z => f z * s.value z,
             support := ?_,
             cost := s.cost,
             costLower := s.costLower,
             costLower_positive := s.costLower_positive,
             cost_comparison := ?_,
             cost_positive := ?_,
             prefactor := s.prefactor * Real.exp c,
             prefactor_positive := mul_pos s.prefactor_positive (Real.exp_pos c),
             precision := lam * s.precision,
             precision_positive := mul_pos hlam s.precision_positive,
             estimate := ?_ }, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro z hz
    exact s.support (fun h => hz (by simp [h]))
  · intro z hz hReady hne
    exact s.cost_comparison z hz hReady (fun h => hne (by simp [h]))
  · intro z hz hReady hne
    exact s.cost_positive z hz hReady (fun h => hne (by simp [h]))
  · intro z hz hReady
    by_cases hv : s.value z = 0
    · simp only [hv, mul_zero, norm_zero]
      exact le_of_lt (mul_pos (mul_pos s.prefactor_positive (Real.exp_pos c))
        (Real.exp_pos _))
    · have hfnorm : ‖f z‖ ≤ Real.exp ((1 - lam) * s.precision * s.cost z + c) :=
        norm_le_exp_of_logPlusNorm (hf z hz hReady hv)
      rw [norm_mul]
      calc ‖f z‖ * ‖s.value z‖
          ≤ Real.exp ((1 - lam) * s.precision * s.cost z + c) *
              (s.prefactor * Real.exp (-s.precision * s.cost z)) :=
            mul_le_mul hfnorm (s.estimate z hz hReady) (norm_nonneg _)
              (Real.exp_pos _).le
        _ = s.prefactor * Real.exp (((1 - lam) * s.precision * s.cost z + c) +
              (-s.precision * s.cost z)) := by
            rw [show Real.exp ((1 - lam) * s.precision * s.cost z + c) *
                  (s.prefactor * Real.exp (-s.precision * s.cost z)) =
                s.prefactor * (Real.exp ((1 - lam) * s.precision * s.cost z + c) *
                  Real.exp (-s.precision * s.cost z)) by ring,
              ← Real.exp_add]
        _ = (s.prefactor * Real.exp c) * Real.exp (-(lam * s.precision) * s.cost z) := by
            rw [show ((1 - lam) * s.precision * s.cost z + c) + (-s.precision * s.cost z)
                = -(lam * s.precision) * s.cost z + c by ring,
              Real.exp_add]
            ring

private def expBgRoomBound (W : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b W ι) : ℝ :=
  (W.taylorOrder + 2 : ℝ) * A.commonBound * (1 + A.commonBound ^ 2) ^ (W.taylorOrder + 1)

private theorem expBgRoomBound_nonneg (W : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b W ι) : 0 ≤ expBgRoomBound W A := by
  unfold expBgRoomBound
  have := A.commonBound_positive
  positivity

private theorem norm_list_prod_le_pow {α : Type*} (us : List α) (f : α → ℂ)
    {B : ℝ} (hB0 : 0 ≤ B) (hf : ∀ u ∈ us, ‖f u‖ ≤ B) :
    ‖(us.map f).prod‖ ≤ B ^ us.length := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
    exact mul_le_mul (hf u List.mem_cons_self)
      (ih fun v hv => hf v (List.mem_cons_of_mem u hv))
      (norm_nonneg _) hB0

private theorem expSourceCoeff_logPlusNorm_le (C : PacketCore Tag F n b)
    {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (a : ι) (sign : Bool) (p l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (N : ℕ) (hN : word.length ≤ N)
    {t : ExponentialSourceTerm_expBg (n + k)} (ht : t ∈ exponentialSourceForm_expBg word)
    {z : ℂ} (hz : z ∈ ((A.test a).geometry.room sign p).domain)
    {V : ℝ} (hV1 : 1 ≤ V)
    (hbg : ∀ v, v.Sublist word → logPlusNorm (((E a).background sign p l).jet v z) ≤ V) :
    logPlusNorm (expSourceCoeff C (E a) sign p l t z) ≤
      ((N : ℝ) + expBgRoomBound W A + 1) * V := by
  have hp_spec := (exponentialSourceForm_expBg_spec word).2 t ht
  have hp_len : t.factorWords.length ≤ N :=
    (exponentialSourceForm_expBg_factorWords_length word ht).trans hN
  have hV0 : 0 ≤ V := by linarith
  have hexpV1 : 1 ≤ Real.exp V := Real.one_le_exp hV0
  have hprod_le : ‖(t.factorWords.map fun u => ((E a).background sign p l).jet u z).prod‖ ≤
      Real.exp ((N : ℝ) * V) := by
    calc ‖(t.factorWords.map fun u => ((E a).background sign p l).jet u z).prod‖
        ≤ (Real.exp V) ^ t.factorWords.length :=
          norm_list_prod_le_pow t.factorWords
            (fun u => ((E a).background sign p l).jet u z) (Real.exp_pos V).le
            (fun u hu => norm_le_exp_of_logPlusNorm (hbg u (hp_spec.2.2 u hu)))
      _ ≤ (Real.exp V) ^ N := pow_le_pow_right₀ hexpV1 hp_len
      _ = Real.exp ((N : ℝ) * V) := (Real.exp_nat_mul V N).symm
  have hbg0_norm : ‖((E a).background sign p l).jet [] z‖ ≤ expBgRoomBound W A := by
    rw [(E a).background_identity sign p l z hz]
    exact norm_band_background_le_room A a sign p l hz
  have hexp_le : ‖Complex.exp (((E a).background sign p l).jet [] z)‖ ≤
      Real.exp (expBgRoomBound W A) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hbg0_norm)
  have hnorm : ‖expSourceCoeff C (E a) sign p l t z‖ ≤
      Real.exp ((N : ℝ) * V + expBgRoomBound W A) := by
    unfold expSourceCoeff
    rw [hp_spec.1, one_mul, norm_mul, Real.exp_add]
    exact mul_le_mul hprod_le hexp_le (norm_nonneg _) (Real.exp_pos _).le
  have hC0 : 0 ≤ expBgRoomBound W A := expBgRoomBound_nonneg W A
  have hsum0 : 0 ≤ (N : ℝ) * V + expBgRoomBound W A := by positivity
  have hlog : logPlusNorm (expSourceCoeff C (E a) sign p l t z) ≤
      (N : ℝ) * V + expBgRoomBound W A := by
    unfold logPlusNorm
    have hmax : max 1 ‖expSourceCoeff C (E a) sign p l t z‖ ≤
        Real.exp ((N : ℝ) * V + expBgRoomBound W A) :=
      max_le (Real.one_le_exp hsum0) hnorm
    calc Real.log (max 1 ‖expSourceCoeff C (E a) sign p l t z‖)
        ≤ Real.log (Real.exp ((N : ℝ) * V + expBgRoomBound W A)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
      _ = (N : ℝ) * V + expBgRoomBound W A := Real.log_exp _
  have h1 : expBgRoomBound W A ≤ (expBgRoomBound W A + 1) * V :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by linarith) hV1)
  linarith

private def expLossConst (C : PacketCore Tag F n b) (W : PacketRequest m n k b) {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (N : ℕ) : ℝ :=
  ((N : ℝ) + expBgRoomBound W A + 2) * max 1 B.sourcePrecision⁻¹

private theorem one_le_expLossConst (C : PacketCore Tag F n b) (W : PacketRequest m n k b) {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (N : ℕ) : 1 ≤ expLossConst C W B N := by
  unfold expLossConst
  have hC0 : 0 ≤ expBgRoomBound W A := expBgRoomBound_nonneg W A
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : 1 ≤ (N : ℝ) + expBgRoomBound W A + 2 := by linarith
  have h2 : 1 ≤ max (1 : ℝ) B.sourcePrecision⁻¹ := le_max_left 1 _
  exact one_le_mul_of_one_le_of_one_le h1 h2

private theorem expSourceCoeff_active_loss (C : PacketCore Tag F n b) (l : Fin m) {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (eta c : ℝ) (hEta : 0 ≤ eta) (hc : 0 ≤ c)
    (Hs : RateThreshold m)
    (hSource : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c Hs)
    (s : PacketSourceIndex B.toUniformPacketBounds)
    (word : List (ComplexDerivativeSlot (n + k))) (N : ℕ) (hN : word.length ≤ N)
    (hwords : ∀ v, v.Sublist word → v ∈ W.derivatives)
    {t : ExponentialSourceTerm_expBg (n + k)} (ht : t ∈ exponentialSourceForm_expBg word)
    {z : ℂ} (hz : z ∈ ((A.test s.member).geometry.room s.sign s.band).domain)
    (hz_act : z ∈ s.active)
    (hHs : Hs.Ready (A.test s.member).path z.re) :
    logPlusNorm (expSourceCoeff C (E s.member) s.sign s.band l t z) ≤
      expLossConst C W B N * (eta * s.term.cost z + c + 1) := by
  have hBr := hz_act.1.1.2.2
  have hv := hz_act.2
  set p_inv := max (1 : ℝ) B.sourcePrecision⁻¹
  have hp_inv1 : 1 ≤ p_inv := le_max_left 1 _
  have hp_inv_le : B.sourcePrecision⁻¹ ≤ p_inv := le_max_right 1 _
  have hloss_nonneg : 0 ≤ eta := hEta
  have hcost_pos : 0 < s.term.cost z := s.term.cost_positive z hz hBr hv
  have hBc_nonneg : 0 ≤ c := hc
  set X := eta * s.term.cost z
  have hX0 : 0 ≤ X := mul_nonneg hloss_nonneg hcost_pos.le
  set V := p_inv * X + c + 1
  have hV1 : 1 ≤ V := by
    have : 0 ≤ p_inv * X := mul_nonneg (by linarith) hX0
    linarith
  have hbg : ∀ v, v.Sublist word →
      logPlusNorm (((E s.member).background s.sign s.band l).jet v z) ≤ V := by
    cases hm : s.term.mechanism with
    | cutoff cutoffIndex r hr hd hl cos hcut =>
      have hnone : s.term.mechanism.joinIndex = none := by
        simp [hm, SourceMechanism.joinIndex]
      have hXV : X + c ≤ V := by
        have h1 : 1 * X ≤ p_inv * X := mul_le_mul_of_nonneg_right hp_inv1 hX0
        linarith
      intro v hv_sub
      exact (hSource.cutoff_background_loss s hnone l v (hwords v hv_sub) z hz_act hHs).trans hXV
    | join j' hj' =>
      have hsome : s.term.mechanism.joinIndex = some j' := by
        simp [hm, SourceMechanism.joinIndex]
      have hJ := hSource.join_factor_loss s j' hsome z hz_act hHs
      have hcomp := s.term.cost_comparison z hz hBr hv
      rw [hm] at hcomp
      change s.term.costLower * (A.test s.member).path.joinCost j' z.re ≤ s.term.cost z at hcomp
      have hprec_pos : 0 < B.sourcePrecision := B.sourcePrecision_positive
      have hcost_low : B.sourcePrecision ≤ s.term.costLower :=
        B.source_cost_lower s.member s.sign s.band s.atom s.requested s.word s.word_requested
          s.direction s.index
      have hjoin_le : B.sourcePrecision * (A.test s.member).path.joinCost j' z.re ≤
          s.term.cost z := by
        rcases le_or_gt 0 ((A.test s.member).path.joinCost j' z.re) with h0 | hneg
        · exact (mul_le_mul_of_nonneg_right hcost_low h0).trans hcomp
        · have : B.sourcePrecision * (A.test s.member).path.joinCost j' z.re ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hprec_pos.le hneg.le
          linarith
      have hjoin_inv : (A.test s.member).path.joinCost j' z.re ≤ p_inv * s.term.cost z := by
        have h1 : (A.test s.member).path.joinCost j' z.re =
            B.sourcePrecision⁻¹ *
              (B.sourcePrecision * (A.test s.member).path.joinCost j' z.re) := by
          rw [← mul_assoc, inv_mul_cancel₀ hprec_pos.ne', one_mul]
        rw [h1]
        calc B.sourcePrecision⁻¹ * (B.sourcePrecision * (A.test s.member).path.joinCost j' z.re)
            ≤ B.sourcePrecision⁻¹ * s.term.cost z :=
              mul_le_mul_of_nonneg_left hjoin_le (inv_nonneg.mpr hprec_pos.le)
          _ ≤ p_inv * s.term.cost z :=
              mul_le_mul_of_nonneg_right hp_inv_le hcost_pos.le
      have hJV : eta * (A.test s.member).path.joinCost j' z.re +
          c ≤ V := by
        have h1 : eta * (A.test s.member).path.joinCost j' z.re ≤ p_inv * X := by
          calc eta * (A.test s.member).path.joinCost j' z.re
              ≤ eta * (p_inv * s.term.cost z) :=
                mul_le_mul_of_nonneg_left hjoin_inv hloss_nonneg
            _ = p_inv * X := by ring
        linarith
      intro v hv_sub
      exact (hJ.2.2.1 s.sign s.band l hj' v (hwords v hv_sub) hz).trans hJV
  have hcoeff := expSourceCoeff_logPlusNorm_le C A E s.member s.sign s.band l word N hN ht
    hz hV1 hbg
  set C₀ := (N : ℝ) + expBgRoomBound W A + 1
  have hC₀_nonneg : 0 ≤ C₀ := by
    have := expBgRoomBound_nonneg W A
    positivity
  have hV_le : V ≤ p_inv * (X + c + 1) := by
    have h : 0 ≤ (p_inv - 1) * (c + 1) := mul_nonneg (by linarith) (by linarith)
    dsimp only [V]
    nlinarith
  calc logPlusNorm (expSourceCoeff C (E s.member) s.sign s.band l t z)
      ≤ C₀ * V := hcoeff
    _ ≤ (C₀ + 1) * (p_inv * (X + c + 1)) :=
        mul_le_mul (by linarith) hV_le (by linarith) (by linarith)
    _ = expLossConst C W B N * (X + c + 1) := by
        unfold expLossConst
        dsimp only [C₀, p_inv, X]
        ring

private def strengthenPacketSource_expBg (C : PacketCore Tag F n b)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} {E : PacketEvaluation C T}
    {sign : Bool} {j : Fin m} {H₀ H : RateThreshold m} (s : PacketSource E sign j H₀)
    (hH : ∀ u, H.Ready T.path u → H₀.Ready T.path u) : PacketSource E sign j H where
  mechanism := s.mechanism
  value := s.value
  support := s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz hr hv => s.cost_comparison z hz (hH z.re hr) hv
  cost_positive := fun z hz hr hv => s.cost_positive z hz (hH z.re hr) hv
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := fun z hz hr => s.estimate z hz (hH z.re hr)

private structure ExpSourceItem (C : PacketCore Tag F n b) {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (a : ι) (sign : Bool) (band : Fin m)
    (H : RateThreshold m) (prec P reserve : ℝ) where
  source : PacketSource (E a) sign band H
  base : PacketSourceIndex B.toUniformPacketBounds
  base_member : base.member = a
  base_sign : base.sign = sign
  base_band : base.band = band
  source_factor : IndependentDerivatives.SourceFactorRetained B source (1 / 2 : ℝ)
  precision_le : prec ≤ source.precision
  prefactor_le : source.prefactor ≤ P
  costLower_le : prec ≤ source.costLower
  join_cert : ∀ j' : Fin m, source.mechanism.joinIndex = some j' →
    base.term.mechanism.joinIndex = some j' ∧
      (∀ z ∈ ((A.test a).geometry.room sign band).domain, H.Ready (A.test a).path z.re →
        source.value z ≠ 0 → z ∈ base.active) ∧
      B.joinReserve * (base.term.precision * base.term.costLower) ≤
        reserve * (source.precision * source.costLower)

private def mkExpSourceItem (C : PacketCore Tag F n b) (l : Fin m) {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (N : ℕ)
    (eta c : ℝ) (hEta : 0 ≤ eta) (hc : 0 ≤ c) (Hs H : RateThreshold m)
    (hSource : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c Hs)
    (hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons)
    (hHS : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons)
    (hHs_loss : ∀ (s : PacketSourceIndex B.toUniformPacketBounds) (z : ℂ),
      z ∈ ((A.test s.member).geometry.room s.sign s.band).domain →
      Hs.Ready (A.test s.member).path z.re → s.term.value z ≠ 0 →
      expLossConst C W B N * (eta * s.term.cost z + c + 1) ≤
        (1 - (1 + B.joinReserve) / 2) * s.term.precision * s.term.cost z +
          expLossConst C W B N * (c + 1))
    (a : ι) (sign : Bool) (band : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (hN : word.length ≤ N)
    (hwords : ∀ v, v.Sublist word → v ∈ W.derivatives)
    (direction : DefectDirection (n + k))
    (t : ExponentialSourceTerm_expBg (n + k)) (ht : t ∈ exponentialSourceForm_expBg word)
    (q_b : Fin (B.sources a sign band (.background sign band l)
      (Or.inr (Or.inl ⟨l, rfl⟩)) t.sourceWord
      (hwords t.sourceWord ((exponentialSourceForm_expBg_spec word).2 t ht).2.1)
      direction).count) :
    ExpSourceItem C B a sign band H
      (((1 + B.joinReserve) / 2) * B.sourcePrecision)
      (B.constant * Real.exp (expLossConst C W B N * (c + 1)))
      ((1 + B.joinReserve) / 2) :=
  let reserve : ℝ := (1 + B.joinReserve) / 2
  let K_loss : ℝ := expLossConst C W B N * (c + 1)
  have hres0 : 0 < reserve := by
    have := B.joinReserve_positive
    change 0 < (1 + B.joinReserve) / 2
    linarith
  have hres1 : reserve ≤ 1 := by
    have := B.joinReserve_lt_one
    change (1 + B.joinReserve) / 2 ≤ 1
    linarith
  let s_idx : PacketSourceIndex B.toUniformPacketBounds :=
    { member := a
      sign := sign
      band := band
      atom := .background sign band l
      requested := Or.inr (Or.inl ⟨l, rfl⟩)
      word := t.sourceWord
      word_requested := hwords t.sourceWord ((exponentialSourceForm_expBg_spec word).2 t ht).2.1
      direction := direction
      index := q_b }
  let region := (A.test a).sourceRegion B.threshold sign band (.background sign band l : PacketAtom C)
  let original : PacketSource (E a) sign band H :=
    strengthenPacketSource_expBg C s_idx.term (fun _ hr e he => hr e (hHB e he))
  let s_str := sourceOnUse region original
  have active {z : ℂ} (hv : s_str.value z ≠ 0) : z ∈ s_idx.active :=
    sourceOnUse_active region original hv
  have hf_bound : ∀ z ∈ ((A.test a).geometry.room sign band).domain,
      H.Ready (A.test a).path z.re → s_str.value z ≠ 0 →
      logPlusNorm (expSourceCoeff C (E a) sign band l t z) ≤
        (1 - reserve) * s_str.precision * s_str.cost z + K_loss := by
    intro z hz hr hv
    have hSready : Hs.Ready (A.test a).path z.re := fun e he => hr e (hHS e he)
    exact (expSourceCoeff_active_loss C l B eta c hEta hc Hs hSource s_idx word N hN hwords ht hz (active hv) hSready).trans
      (hHs_loss s_idx z hz hSready (active hv).2)
  let prod := retainedProduct_expBg C s_str (expSourceCoeff C (E a) sign band l t)
    reserve hres0 hres1 K_loss hf_bound
  let s' := prod.choose
  have hs' := prod.choose_spec
  { source := s'
    base := s_idx
    base_member := rfl
    base_sign := rfl
    base_band := rfl
    precision_le := by
      rw [hs'.2.2.2.2.1]
      exact mul_le_mul_of_nonneg_left
        (B.source_precision a sign band _ _ _ _ direction q_b) hres0.le
    prefactor_le := by
      rw [hs'.2.2.2.2.2]
      exact mul_le_mul_of_nonneg_right
        (B.source_prefactor a sign band _ _ _ _ direction q_b) (Real.exp_pos _).le
    costLower_le := by
      rw [hs'.2.2.2.1]
      have h1 : reserve * B.sourcePrecision ≤ 1 * B.sourcePrecision :=
        mul_le_mul_of_nonneg_right hres1 B.sourcePrecision_positive.le
      rw [one_mul] at h1
      exact h1.trans (B.source_cost_lower a sign band _ _ _ _ direction q_b)
    source_factor := by
      refine ⟨s_idx, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact heq_of_eq hs'.1
      · exact hs'.2.2.1
      · rw [hs'.2.2.2.2.1]
        change (1 / 2 : ℝ) * s_idx.term.precision ≤ reserve * s_idx.term.precision
        have hhalf : (1 / 2 : ℝ) ≤ reserve := by
          dsimp only [reserve]
          have := B.joinReserve_positive
          linarith
        exact mul_le_mul_of_nonneg_right hhalf s_idx.term.precision_positive.le
      · rw [hs'.2.2.2.1]
        change (1 / 2 : ℝ) * s_idx.term.costLower ≤ s_idx.term.costLower
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1)
            s_idx.term.costLower_positive.le)
      · intro z hz hr hv
        rw [congrFun hs'.2.1 z] at hv
        exact active (right_ne_zero_of_mul hv)
    join_cert := by
      intro j' hj'
      rw [hs'.1] at hj'
      refine ⟨hj', ⟨fun z hz hr hv => ?_, ?_⟩⟩
      · rw [congrFun hs'.2.1 z] at hv
        exact active (right_ne_zero_of_mul hv)
      · rw [hs'.2.2.2.2.1, hs'.2.2.2.1]
        change B.joinReserve * (s_idx.term.precision * s_idx.term.costLower) ≤
          reserve * (reserve * s_idx.term.precision * s_idx.term.costLower)
        rw [show reserve * (reserve * s_idx.term.precision * s_idx.term.costLower) =
          (reserve * reserve) * (s_idx.term.precision * s_idx.term.costLower) by ring]
        have hres_sq : B.joinReserve ≤ reserve * reserve := by
          have hsq : 0 ≤ ((1 - B.joinReserve) / 2) ^ 2 := sq_nonneg _
          change B.joinReserve ≤ ((1 + B.joinReserve) / 2) * ((1 + B.joinReserve) / 2)
          nlinarith
        exact mul_le_mul_of_nonneg_right hres_sq
          (mul_nonneg s_idx.term.precision_positive.le s_idx.term.costLower_positive.le) }

private theorem mkExpSourceItem_value (C : PacketCore Tag F n b) (l : Fin m)
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (N : ℕ)
    (eta c : ℝ) (hEta : 0 ≤ eta) (hc : 0 ≤ c) (Hs H : RateThreshold m)
    (hSource : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c Hs)
    (hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons)
    (hHS : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons)
    (hHs_loss : ∀ (s : PacketSourceIndex B.toUniformPacketBounds) (z : ℂ),
      z ∈ ((A.test s.member).geometry.room s.sign s.band).domain →
      Hs.Ready (A.test s.member).path z.re → s.term.value z ≠ 0 →
      expLossConst C W B N * (eta * s.term.cost z + c + 1) ≤
        (1 - (1 + B.joinReserve) / 2) * s.term.precision * s.term.cost z +
          expLossConst C W B N * (c + 1))
    (a : ι) (sign : Bool) (band : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (hN : word.length ≤ N)
    (hwords : ∀ v, v.Sublist word → v ∈ W.derivatives)
    (direction : DefectDirection (n + k))
    (t : ExponentialSourceTerm_expBg (n + k)) (ht : t ∈ exponentialSourceForm_expBg word)
    (q_b : Fin (B.sources a sign band (.background sign band l)
      (Or.inr (Or.inl ⟨l, rfl⟩)) t.sourceWord
      (hwords t.sourceWord ((exponentialSourceForm_expBg_spec word).2 t ht).2.1)
      direction).count) (z : ℂ)
    (hz : z ∈ (A.test a).sourceRegion B.threshold sign band (.background sign band l : PacketAtom C)) :
    (mkExpSourceItem C l B N eta c hEta hc Hs H hSource hHB hHS hHs_loss a sign band word hN hwords
      direction t ht q_b).source.value z =
      expSourceCoeff C (E a) sign band l t z *
        ((B.sources a sign band (.background sign band l)
          (Or.inr (Or.inl ⟨l, rfl⟩)) t.sourceWord
          (hwords t.sourceWord ((exponentialSourceForm_expBg_spec word).2 t ht).2.1)
          direction).source q_b).value z := by
  let reserve : ℝ := (1 + B.joinReserve) / 2
  let K_loss : ℝ := expLossConst C W B N * (c + 1)
  have hres0 : 0 < reserve := by
    have := B.joinReserve_positive
    change 0 < (1 + B.joinReserve) / 2
    linarith
  have hres1 : reserve ≤ 1 := by
    have := B.joinReserve_lt_one
    change (1 + B.joinReserve) / 2 ≤ 1
    linarith
  let s_idx : PacketSourceIndex B.toUniformPacketBounds :=
    { member := a
      sign := sign
      band := band
      atom := .background sign band l
      requested := Or.inr (Or.inl ⟨l, rfl⟩)
      word := t.sourceWord
      word_requested := hwords t.sourceWord ((exponentialSourceForm_expBg_spec word).2 t ht).2.1
      direction := direction
      index := q_b }
  let region := (A.test a).sourceRegion B.threshold sign band (.background sign band l : PacketAtom C)
  let original : PacketSource (E a) sign band H :=
    strengthenPacketSource_expBg C s_idx.term (fun _ hr e he => hr e (hHB e he))
  let s_str := sourceOnUse region original
  have active {z : ℂ} (hv : s_str.value z ≠ 0) : z ∈ s_idx.active :=
    sourceOnUse_active region original hv
  have hf_bound : ∀ z ∈ ((A.test a).geometry.room sign band).domain,
      H.Ready (A.test a).path z.re → s_str.value z ≠ 0 →
      logPlusNorm (expSourceCoeff C (E a) sign band l t z) ≤
        (1 - reserve) * s_str.precision * s_str.cost z + K_loss := by
    intro z' hz' hr' hv'
    exact (expSourceCoeff_active_loss C l B eta c hEta hc Hs hSource s_idx word N hN hwords ht
      hz' (active hv')
      (fun e he => hr' e (hHS e he))).trans
      (hHs_loss s_idx z' hz' (fun e he => hr' e (hHS e he)) (active hv').2)
  refine (congrFun (retainedProduct_expBg C s_str (expSourceCoeff C (E a) sign band l t)
    reserve hres0 hres1 K_loss hf_bound).choose_spec.2.1 z).trans ?_
  exact congrArg (expSourceCoeff C (E a) sign band l t z * ·) (sourceOnUse_value region original hz)

private def pmapFlatMap_expBg {α β : Type*} : (l : List α) → (∀ x ∈ l, List β) → List β
  | [], _ => []
  | a :: l, f =>
    f a List.mem_cons_self ++ pmapFlatMap_expBg l (fun x hx => f x (List.mem_cons_of_mem a hx))

private theorem length_pmapFlatMap_le_mul_expBg {α β : Type*} (l : List α) (f : ∀ x ∈ l, List β)
    (M : ℕ) (hM : ∀ x (hx : x ∈ l), (f x hx).length ≤ M) :
    (pmapFlatMap_expBg l f).length ≤ l.length * M := by
  induction l with
  | nil => simp [pmapFlatMap_expBg]
  | cons a l ih =>
    simp only [pmapFlatMap_expBg, List.length_append, List.length_cons]
    have ha := hM a List.mem_cons_self
    have hl := ih (fun x hx => f x (List.mem_cons_of_mem a hx))
      (fun x hx => hM x (List.mem_cons_of_mem a hx))
    calc (f a List.mem_cons_self).length +
          (pmapFlatMap_expBg l fun x hx => f x (List.mem_cons_of_mem a hx)).length
        ≤ M + l.length * M := Nat.add_le_add ha hl
      _ = (l.length + 1) * M := by ring

private theorem length_pmapFlatMap_eq_zero_expBg {α β : Type*} (l : List α) (f : ∀ x ∈ l, List β)
    (h0 : ∀ x (hx : x ∈ l), (f x hx).length = 0) :
    (pmapFlatMap_expBg l f).length = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [pmapFlatMap_expBg, List.length_append]
    rw [h0 a List.mem_cons_self,
      ih (fun x hx => f x (List.mem_cons_of_mem a hx))
        (fun x hx => h0 x (List.mem_cons_of_mem a hx))]

private theorem sum_map_pmapFlatMap_expBg {α β : Type*} (l : List α) (f : ∀ x ∈ l, List β)
    (v : β → ℂ) (g : α → ℂ)
    (hg : ∀ x (hx : x ∈ l), ((f x hx).map v).sum = g x) :
    ((pmapFlatMap_expBg l f).map v).sum = (l.map g).sum := by
  induction l with
  | nil => simp [pmapFlatMap_expBg]
  | cons a l ih =>
    simp only [pmapFlatMap_expBg, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [hg a List.mem_cons_self,
      ih (fun x hx => f x (List.mem_cons_of_mem a hx))
        (fun x hx => hg x (List.mem_cons_of_mem a hx))]

private theorem sum_map_finRange_mul_expBg {n : ℕ} (c : ℂ) (f : Fin n → ℂ)
    {β : Type*} (mk : Fin n → β) (v : β → ℂ)
    (hv : ∀ q : Fin n, v (mk q) = c * f q) :
    (((List.finRange n).map mk).map v).sum = c * ∑ q : Fin n, f q := by
  rw [List.map_map, Fin.sum_univ_def, ← list_sum_map_mul_left]
  apply list_sum_congr
  intro q _
  exact hv q

private theorem fin_sum_get_eq_map_sum_expBg {α : Type*} (l : List α) (f : α → ℂ) :
    (∑ q : Fin l.length, f (l.get q)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ q : Fin (l.length + 1), f ((a :: l).get q)) = f a + (l.map f).sum
    rw [Fin.sum_univ_succ]
    exact congrArg (f a + ·) ih

/-- The selected exponential has the same local defect formula at
an interior band and at the last band. The actual representative on the
room determines the sources, including their original precision and join.
Source: 03-separation.tex:91–112,174–205 and 04-calculus.tex:95–109,356–402,407–452. -/
theorem exponentialBandSources (C : PacketCore Tag F n b) (p l : Fin m)
    (S W : PacketRequest m n k b) (back : S.backstep ≤ W.backstep)
    (words : S.derivatives ⊆ W.derivatives)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    {V : PacketAtlas Tag F n b} (L : ∀ a, TailEvalOn S V (E a))
    (dom : ∀ a sign (j : Fin m) α, S.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ((A.test a).geometry.room sign j).domain ⊆ (L a).domain sign ⟨j.castSucc, α⟩)
    (jets : ∀ a sign w z, z ∈ ((A.test a).geometry.room sign p).domain →
      ((L a).raw sign ⟨p.castSucc, 0⟩).jet w z = complexIndependentJet w
        (repValue (liftedExp (C.background sign p l)) ((E a).lift sign p) ((A.test a).input z))
        ((A.test a).input z))
    (off : ∀ a sign (j : Fin m) α,
      (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨p.castSucc, 0⟩ →
      ∀ w z, ((L a).raw sign ⟨j.castSucc, α⟩).jet w z = 0) :
    ∃ Hs : RateThreshold m, (∀ e ∈ Hs.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∃ (count : ℕ) (prec P reserve : ℝ), 0 < prec ∧ 0 < reserve ∧ reserve < 1 ∧
    (1 / 2 : ℝ) * B.sourcePrecision ≤ prec ∧ B.joinReserve ≤ reserve ∧
    ∀ H : RateThreshold m, (∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons) →
      (∀ e ∈ Hs.comparisons, e ∈ H.comparisons) →
      ∃ sources : ∀ a sign (j : Fin m) α, S.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
          ∀ word ∈ S.derivatives, ∀ direction,
            TailSourcesOn (L a)
              sign j α word direction H,
        (∀ a sign j α ha word hw direction,
          (sources a sign j α ha word hw direction).count ≤ count) ∧
        (∀ a sign j α ha word hw direction q,
          prec ≤ ((sources a sign j α ha word hw direction).source q).precision) ∧
        (∀ a sign j α ha word hw direction q,
          ((sources a sign j α ha word hw direction).source q).prefactor ≤ P) ∧
        (∀ a sign j α ha word hw direction q,
          prec ≤ ((sources a sign j α ha word hw direction).source q).costLower) ∧
        (∀ a sign j α ha word hw direction q (j' : Fin m),
          ((sources a sign j α ha word hw direction).source q).mechanism.joinIndex = some j' →
          ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = some j' ∧
            s.member = a ∧ s.sign = sign ∧ s.band = j ∧
            (∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
              ((sources a sign j α ha word hw direction).source q).value z ≠ 0 →
                z ∈ s.active) ∧
            B.joinReserve * (s.term.precision * s.term.costLower) ≤
              reserve * (((sources a sign j α ha word hw direction).source q).precision *
                ((sources a sign j α ha word hw direction).source q).costLower)) ∧
        (∀ a sign j α ha word hw direction q,
          ∃ s : PacketSourceIndex B.toUniformPacketBounds,
            s.member = a ∧ s.sign = sign ∧ s.band = j ∧
            HEq ((sources a sign j α ha word hw direction).source q).mechanism s.term.mechanism ∧
            ((sources a sign j α ha word hw direction).source q).cost = s.term.cost ∧
            (1 / 2 : ℝ) * s.term.precision ≤
              ((sources a sign j α ha word hw direction).source q).precision ∧
            (1 / 2 : ℝ) * s.term.costLower ≤
              ((sources a sign j α ha word hw direction).source q).costLower ∧
            ∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
              ((sources a sign j α ha word hw direction).source q).value z ≠ 0 → z ∈ s.active) := by
  let N : ℕ := wordBound S
  set reserve : ℝ := (1 + B.joinReserve) / 2 with hres_def
  have hres0 : 0 < reserve := by have := B.joinReserve_positive; linarith
  have hres1 : reserve < 1 := by have := B.joinReserve_lt_one; linarith
  let M0 : ℝ := expLossConst C W B N
  have hM0 : 1 ≤ M0 := one_le_expLossConst C W B N
  obtain ⟨eta0, c0, Hs, hEta0, hc0, hHs_expr, hB0, hHs_loss⟩ :=
    retainedFactorLossThreshold_expBg C B reserve hres0 hres1 M0 hM0
  let K_loss : ℝ := M0 * (c0 + 1)
  let prec : ℝ := reserve * B.sourcePrecision
  have hprec : 0 < prec := mul_pos hres0 B.sourcePrecision_positive
  let P : ℝ := B.constant * Real.exp K_loss
  let count : ℕ := (N + 1) * N.factorial * B.sourceCount
  have hlen : ∀ word ∈ S.derivatives, word.length ≤ N :=
    fun word hw => Finset.le_sup (f := List.length) hw
  have hwordW : ∀ word ∈ S.derivatives, ∀ v, v.Sublist word →
      v ∈ W.derivatives := by
    intro word hw v hv
    exact words (S.derivatives_sublist word hw v hv)
  refine ⟨Hs, hHs_expr, count, prec, P, reserve, hprec, hres0, hres1, ?_, ?_, ?_⟩
  · change (1 / 2 : ℝ) * B.sourcePrecision ≤ reserve * B.sourcePrecision
    have hhalf : (1 / 2 : ℝ) ≤ reserve := by
      dsimp only [reserve]
      have := B.joinReserve_positive
      linarith
    exact mul_le_mul_of_nonneg_right hhalf B.sourcePrecision_positive.le
  · dsimp only [reserve]
    have := B.joinReserve_lt_one
    linarith
  · intro H hHB hHS
    let itemList : ∀ a sign (j : Fin m) (α : Space j.val)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ S.derivatives → DefectDirection (n + k) →
        List (ExpSourceItem C B a sign j H prec P reserve) :=
      fun a sign j α word hw direction =>
        letI : Decidable ((⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩) := Classical.dec _
        if (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩ then
          pmapFlatMap_expBg (exponentialSourceForm_expBg word) fun t ht =>
            (List.finRange (B.sources a sign j (.background sign j l)
              (Or.inr (Or.inl ⟨l, rfl⟩)) t.sourceWord
              (hwordW word hw t.sourceWord ((exponentialSourceForm_expBg_spec word).2 t ht).2.1)
              direction).count).map fun q_b =>
                mkExpSourceItem C l B N eta0 c0 hEta0.le hc0 Hs H hB0 hHB hHS hHs_loss a sign j word
                  (hlen word hw) (hwordW word hw) direction t ht q_b
        else []
    have orig (a : ι) := (A.test a).ownerRegion_onTail_subset (L a).room
    let sources : ∀ a sign (j : Fin m) α, S.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word ∈ S.derivatives, ∀ direction,
          TailSourcesOn (L a)
            sign j α word direction H :=
      fun a sign j α ha word hw direction =>
        { count := (itemList a sign j α word hw direction).length
          cutoff := fun _ c => ⟨(E a).cutoffDomain c, (E a).cutoff c⟩
          source := fun q => ((itemList a sign j α word hw direction).get q).source
          domain := fun _ hz => dom a sign j α ha (orig a sign j .band hz.1.1).1
          exact_sum := by
            intro z point
            have hz : z ∈ ((A.test a).geometry.room sign j).domain :=
              (orig a sign j .band point.1.1).1
            have hr : H.Ready (A.test a).path z.re := point.1.2.2
            rw [fin_sum_get_eq_map_sum_expBg (itemList a sign j α word hw direction)
              (fun item => item.source.value z)]
            dsimp only [itemList]
            split_ifs with hlab
            · have hj : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst hlab)
              subst hj
              rw [hlab, exponentialBand_liftedDefect_eq C j l (A.test a) (E a) sign word
                direction _ (jets a sign) hz]
              symm
              refine sum_map_pmapFlatMap_expBg (exponentialSourceForm_expBg word) _
                (fun item : ExpSourceItem C B a sign j H prec P reserve => item.source.value z)
                (fun t => expSourceCoeff C (E a) sign j l t z *
                  liftedDefect ((E a).background sign j l) t.sourceWord direction z)
                fun t ht => ?_
              have hBready : B.threshold.Ready (A.test a).path z.re :=
                fun e he => hr e (hHB e he)
              have here : z ∈ (A.test a).sourceRegion B.threshold sign j
                  (.background sign j l : PacketAtom C) :=
                ⟨⟨orig a sign j .band point.1.1, (sub_le_sub_left back
                  (A.test a).workingAnchor).trans point.1.2.1, hBready⟩, trivial⟩
              let S_base := B.sources a sign j (.background sign j l)
                (Or.inr (Or.inl ⟨l, rfl⟩)) t.sourceWord
                (hwordW word hw t.sourceWord
                  ((exponentialSourceForm_expBg_spec word).2 t ht).2.1)
                direction
              rw [sum_map_finRange_mul_expBg (expSourceCoeff C (E a) sign j l t z)
                (fun q_b => (S_base.source q_b).value z) _
                (fun item : ExpSourceItem C B a sign j H prec P reserve => item.source.value z)
                (fun q_b => mkExpSourceItem_value C l B N eta0 c0 hEta0.le hc0 Hs H hB0 hHB hHS hHs_loss a sign j
                  word (hlen word hw) (hwordW word hw) direction t ht q_b z here),
                ← S_base.exact_sum z here]
              rfl
            · simp only [List.map_nil, List.sum_nil]
              exact liftedDefect_zeroJet_expBg _ (off a sign j α hlab) word direction z
          root_count := by
            intro hj0
            dsimp only [itemList]
            split_ifs with hlab
            · refine length_pmapFlatMap_eq_zero_expBg _ _ fun t ht => ?_
              rw [List.length_map, List.length_finRange]
              exact (B.sources a sign j (.background sign j l)
                (Or.inr (Or.inl ⟨l, rfl⟩)) t.sourceWord
                (hwordW word hw t.sourceWord
                  ((exponentialSourceForm_expBg_spec word).2 t ht).2.1)
                direction).root_count hj0
            · rfl }
    refine ⟨sources, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a sign j α ha word hw direction
      dsimp only [sources, itemList]
      split_ifs with hlab
      · refine (length_pmapFlatMap_le_mul_expBg _ _ B.sourceCount fun t ht => ?_).trans ?_
        · rw [List.length_map, List.length_finRange]
          exact B.source_count a sign j (.background sign j l) _ t.sourceWord _ direction
        · have hw_len := hlen word hw
          have hform_len : (exponentialSourceForm_expBg word).length ≤ (N + 1) * N.factorial :=
            ((exponentialSourceForm_expBg_spec word).1).trans
              (Nat.mul_le_mul (Nat.add_le_add_right hw_len 1) (Nat.factorial_le hw_len))
          exact Nat.mul_le_mul_right B.sourceCount hform_len
      · exact Nat.zero_le count
    · intro a sign j α ha word hw direction q
      exact ((itemList a sign j α word hw direction).get q).precision_le
    · intro a sign j α ha word hw direction q
      exact ((itemList a sign j α word hw direction).get q).prefactor_le
    · intro a sign j α ha word hw direction q
      exact ((itemList a sign j α word hw direction).get q).costLower_le
    · intro a sign j α ha word hw direction q j' hj'
      let item := (itemList a sign j α word hw direction).get q
      have hcert := item.join_cert j' hj'
      exact ⟨item.base, hcert.1, item.base_member, item.base_sign, item.base_band,
        hcert.2.1, hcert.2.2⟩
    · intro a sign j α ha word hw direction q
      exact ((itemList a sign j α word hw direction).get q).source_factor

private def ordinaryProjectionCLM (n k : ℕ) : ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ) (Fin.castAdd k j)

private def ordinaryProjectionRCLM (n k : ℕ) : ComplexSpace (n + k) →L[ℝ] ComplexSpace n :=
  (ordinaryProjectionCLM n k).restrictScalars ℝ

private theorem ordinaryProjectionRCLM_pi_single_castAdd (i : Fin n) (c : ℂ) :
    ordinaryProjectionRCLM n k (Pi.single (Fin.castAdd k i) c : ComplexSpace (n + k)) =
      (Pi.single i c : ComplexSpace n) := by
  ext j
  simp only [ordinaryProjectionRCLM, ordinaryProjectionCLM,
    ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have hne : Fin.castAdd k j ≠ Fin.castAdd k i := fun h => hj (Fin.castAdd_inj.mp h)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]

private theorem ordinaryProjectionRCLM_pi_single_natAdd (i : Fin k) (c : ℂ) :
    ordinaryProjectionRCLM n k (Pi.single (Fin.natAdd n i) c : ComplexSpace (n + k)) = 0 := by
  funext j
  simp only [ordinaryProjectionRCLM, ordinaryProjectionCLM,
    ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply]
  have hne : Fin.castAdd k j ≠ Fin.natAdd n i := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  rw [Pi.single_eq_of_ne hne]

open Filter in
open scoped Topology in
private theorem exists_factor_step {U : Set (ComplexSpace n)} (hU : IsOpen U)
    {F : ComplexSpace (n + k) → ℂ} {G : ComplexSpace n → ℂ} (hG : AnalyticOnNhd ℝ G U)
    (hF : ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ U → F x = G (ordinaryProjection x))
    (j : Fin (n + k)) (im : Bool) :
    ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
      ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ U →
        fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) = G' (ordinaryProjection x) := by
  have hP : ∀ y : ComplexSpace (n + k), ordinaryProjectionRCLM n k y = ordinaryProjection y :=
    fun _ => rfl
  refine Fin.addCases (motive := fun j => ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
      ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ U →
        fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) = G' (ordinaryProjection x))
    ?_ ?_ j
  · intro i
    refine ⟨fun z => fderiv ℝ G z (Pi.single i (if im then Complex.I else 1)), ?_, ?_⟩
    · have hd : AnalyticOnNhd ℝ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℂ
          (Pi.single i (if im then Complex.I else 1))).comp_analyticOnNhd hd
    · intro x hx
      have hxU : ordinaryProjection ⁻¹' U ∈ 𝓝 x :=
        (hU.preimage continuous_ordinaryProjection).mem_nhds hx
      have heq : F =ᶠ[𝓝 x] fun y => G (ordinaryProjection y) :=
        Filter.eventually_of_mem hxU fun y hy => hF y hy
      have hchain : fderiv ℝ (fun y => G (ordinaryProjection y)) x =
          (fderiv ℝ G (ordinaryProjection x)).comp (ordinaryProjectionRCLM n k) := by
        have hgd : DifferentiableAt ℝ G (ordinaryProjection x) :=
          (hG (ordinaryProjection x) hx).differentiableAt
        have h1 : HasFDerivAt (fun y => G (ordinaryProjectionRCLM n k y))
            ((fderiv ℝ G (ordinaryProjectionRCLM n k x)).comp (ordinaryProjectionRCLM n k)) x :=
          hgd.hasFDerivAt.comp x (ordinaryProjectionRCLM n k).hasFDerivAt
        simpa only [hP] using h1.fderiv
      simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
        ordinaryProjectionRCLM_pi_single_castAdd]
  · intro i
    refine ⟨0, analyticOnNhd_const, ?_⟩
    intro x hx
    have hxU : ordinaryProjection ⁻¹' U ∈ 𝓝 x :=
      (hU.preimage continuous_ordinaryProjection).mem_nhds hx
    have heq : F =ᶠ[𝓝 x] fun y => G (ordinaryProjection y) :=
      Filter.eventually_of_mem hxU fun y hy => hF y hy
    have hchain : fderiv ℝ (fun y => G (ordinaryProjection y)) x =
        (fderiv ℝ G (ordinaryProjection x)).comp (ordinaryProjectionRCLM n k) := by
      have hgd : DifferentiableAt ℝ G (ordinaryProjection x) :=
        (hG (ordinaryProjection x) hx).differentiableAt
      have h1 : HasFDerivAt (fun y => G (ordinaryProjectionRCLM n k y))
          ((fderiv ℝ G (ordinaryProjectionRCLM n k x)).comp (ordinaryProjectionRCLM n k)) x :=
        hgd.hasFDerivAt.comp x (ordinaryProjectionRCLM n k).hasFDerivAt
      simpa only [hP] using h1.fderiv
    simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
      ordinaryProjectionRCLM_pi_single_natAdd, map_zero, Pi.zero_apply]

private theorem ordinaryCoefficient_jet_bounded_local {c : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) {K : Set (ComplexSpace n)} (hK : IsCompact K)
    (hKA : K ⊆ A.domain) (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ M : ℝ, ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ K →
      ‖complexIndependentJet word (fun y => A.value (ordinaryProjection y)) x‖ ≤ M := by
  have hmain : ∀ word : List (ComplexDerivativeSlot (n + k)),
      ∃ G : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G A.domain ∧
        ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ A.domain →
          complexIndependentJet word (fun y => A.value (ordinaryProjection y)) x =
            G (ordinaryProjection x) := by
    intro word
    induction word with
    | nil => exact ⟨A.value, AnalyticOnNhd.restrictScalars (𝕜 := ℝ) A.analytic, fun x _ => rfl⟩
    | cons s rest ih =>
      obtain ⟨j, im⟩ := s
      obtain ⟨G, hG, hGj⟩ := ih
      obtain ⟨G', hG', hG'j⟩ :=
        exists_factor_step (U := A.domain)
          (F := fun y => complexIndependentJet rest
            (fun z => A.value (ordinaryProjection z)) y) (G := G) A.domain_open hG hGj j im
      exact ⟨G', hG', fun x hx => by
        simpa only [complexIndependentJet] using hG'j x hx⟩
  obtain ⟨G, hG, hGj⟩ := hmain word
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hG.continuousOn.mono hKA)
  exact ⟨M, fun x hx => by rw [hGj x (hKA hx)]; exact hM _ hx⟩

private lemma exists_uniform_bound_of_list {α : Type} (l : List α) (P : α → ℝ → Prop)
    (hmono : ∀ a x y, x ≤ y → P a x → P a y)
    (h : ∀ a ∈ l, ∃ M : ℝ, 0 ≤ M ∧ P a M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ l, P a M := by
  induction l with
  | nil => exact ⟨0, le_rfl, fun a ha => by cases ha⟩
  | cons x l ih =>
    obtain ⟨Mx, hMx0, hMx⟩ := h x (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨Ml, _hMl0, hMl⟩ := ih (fun a ha => h a (List.mem_cons.mpr (Or.inr ha)))
    refine ⟨max Mx Ml, le_trans hMx0 (le_max_left _ _), ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hmono a Mx (max Mx Ml) (le_max_left _ _) hMx
    · exact hmono a Ml (max Mx Ml) (le_max_right _ _) (hMl a ha)

private lemma lastExpLeaf_bound_step (C : PacketCore Tag F n b) (p l : Fin m)
    {R : PacketRequest m n k b} {W : PacketRequest m n k b}
    (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (sign' : Bool) (α : PacketLabel m) (hα : (sign', α) ∈ tailGrowthLabels R)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (i : ι) (j : Fin m) (sign : Bool) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).domain →
        logPlusNorm
          (complexIndependentJet word
            (fun y => ((lastExpSeries C p l sign').coef (labelLeafCoord p α)).ord.value
              (ordinaryProjection y))
            ((A.test i).input z)) ≤ M := by
  let X := (lastExpSeries C p l sign').coef (labelLeafCoord p α)
  have hmem_atoms : ∀ b₀ ∈ X.atoms, (sign', b₀) ∈ lastExpAtoms C p l R := by
    intro b₀ hb₀
    unfold lastExpAtoms
    classical
    refine List.mem_append_left _ ?_
    rcases Finset.mem_union.mp hα with listed | used
    · exact List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨(sign', α), Finset.mem_toList.mpr listed, List.mem_map.mpr ⟨b₀, hb₀, rfl⟩⟩)
    · obtain ⟨u, hu, he⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨u, hu, List.mem_map.mpr ⟨b₀, hb₀, rfl⟩⟩)
  have hclosed3 : Metric.closedBall (germPoint b) (3 * lastExpRadius C p l R) ⊆ X.ord.domain :=
    closedBall_subset_ord_domain_of_atoms C p l sign' X
      (fun b₀ hb₀ => lastExpRadius_le_of_mem C p l R (hmem_atoms b₀ hb₀))
  let K := Metric.closedBall (germPoint b) (2 * lastExpRadius C p l R)
  have hK : IsCompact K := isCompact_closedBall (germPoint b) (2 * lastExpRadius C p l R)
  have hKA : K ⊆ X.ord.domain := by
    intro y hy
    apply hclosed3
    rw [Metric.mem_closedBall] at hy ⊢
    have hpos := lastExpRadius_pos C p l R
    linarith
  obtain ⟨M0, hM0⟩ := ordinaryCoefficient_jet_bounded_local X.ord hK hKA word
  refine ⟨max 0 (Real.log (max 1 M0)), le_max_left 0 _, ?_⟩
  intro i j sign z hz_room
  have h_ord := ((A.test i).room_ordinary_range hz_room).2
  have h_ball : (A.test i).ordinary.value z ∈
      Metric.ball (germPoint b) (2 * lastExpRadius C p l R) :=
    (hW.2.2.2.2.2.2.2.2.2.2.2.2.1 h_ord).2
  have h_proj_K : ordinaryProjection ((A.test i).input z) ∈ K := by
    rw [ordinaryProjection_input]
    exact Metric.ball_subset_closedBall h_ball
  have hnorm := hM0 ((A.test i).input z) h_proj_K
  unfold logPlusNorm
  have h_le : max 1 ‖complexIndependentJet word
      (fun y => X.ord.value (ordinaryProjection y)) ((A.test i).input z)‖ ≤ max 1 M0 :=
    max_le_max le_rfl hnorm
  have h1 : 0 < max 1 ‖complexIndependentJet word
      (fun y => X.ord.value (ordinaryProjection y)) ((A.test i).input z)‖ :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  exact le_trans (Real.log_le_log h1 h_le) (le_max_right 0 _)

private lemma lastExpLeaf_uniform_lossOffset (C : PacketCore Tag F n b) (p l : Fin m)
    {R : PacketRequest m n k b} {W : PacketRequest m n k b}
    (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι) :
    ∃ lossOffset : ℝ, 0 ≤ lossOffset ∧
      ∀ (sign' : Bool) (α : PacketLabel m), (sign', α) ∈ tailGrowthLabels R →
        ∀ word ∈ R.derivatives,
        ∀ (i : ι) (j : Fin m) (sign : Bool) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).domain →
        logPlusNorm
          (complexIndependentJet word
            (fun y => ((lastExpSeries C p l sign').coef (labelLeafCoord p α)).ord.value
              (ordinaryProjection y))
            ((A.test i).input z)) ≤ lossOffset := by
  let P (x : Bool × PacketLabel m) (M : ℝ) : Prop :=
    ∀ word ∈ R.derivatives,
    ∀ (i : ι) (j : Fin m) (sign : Bool) (z : ℂ),
    z ∈ ((A.test i).geometry.room sign j).domain →
    logPlusNorm
      (complexIndependentJet word
        (fun y => ((lastExpSeries C p l x.1).coef (labelLeafCoord p x.2)).ord.value
          (ordinaryProjection y))
        ((A.test i).input z)) ≤ M
  have hmono : ∀ a x y, x ≤ y → P a x → P a y := by
    intro a x y hxy hP word hw i j sign z hz
    exact le_trans (hP word hw i j sign z hz) hxy
  have hx_bound : ∀ x ∈ (tailGrowthLabels R).toList, ∃ M : ℝ, 0 ≤ M ∧ P x M := by
    intro x hx
    have hx_mem : (x.1, x.2) ∈ tailGrowthLabels R := Finset.mem_toList.mp hx
    let Q (w : List (ComplexDerivativeSlot (n + k))) (Mw : ℝ) : Prop :=
      ∀ (i : ι) (j : Fin m) (sign : Bool) (z : ℂ),
      z ∈ ((A.test i).geometry.room sign j).domain →
      logPlusNorm
        (complexIndependentJet w
          (fun y => ((lastExpSeries C p l x.1).coef (labelLeafCoord p x.2)).ord.value
            (ordinaryProjection y))
          ((A.test i).input z)) ≤ Mw
    have hQmono : ∀ a x' y', x' ≤ y' → Q a x' → Q a y' := by
      intro a x' y' hxy hQ i j sign z hz
      exact le_trans (hQ i j sign z hz) hxy
    obtain ⟨M, hM0, hM⟩ := exists_uniform_bound_of_list
      R.derivatives.toList Q hQmono
      (fun w _ => lastExpLeaf_bound_step C p l hW A x.1 x.2 hx_mem w)
    refine ⟨M, hM0, fun word hw i j sign z hz => ?_⟩
    exact hM word (Finset.mem_toList.mpr hw) i j sign z hz
  obtain ⟨lossOffset, hlossOffset0, h_all⟩ :=
    exists_uniform_bound_of_list (tailGrowthLabels R).toList P hmono hx_bound
  refine ⟨lossOffset, hlossOffset0, fun sign' α hα word hw i j sign z hz => ?_⟩
  exact h_all (sign', α) (Finset.mem_toList.mpr hα) word hw i j sign z hz

private lemma entering_collar_belowSide {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} (hj : 0 < j.val) {z : ℂ}
    (hzc : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar)
    (hzd : z ∈ (G.room sign j).domain) :
    z ∈ (G.room sign j).belowSide := by
  let j₀ : Fin m := ⟨j.val - 1, by omega⟩
  have hj₀_lt : j₀.val + 1 < m := by
    show j.val - 1 + 1 < m
    omega
  have hj_eq : (⟨j₀.val + 1, hj₀_lt⟩ : Fin m) = j :=
    Fin.ext (by show j.val - 1 + 1 = j.val; omega)
  have hu₀ : (G.room sign j₀).start < z.re := hzc.1.1
  have huj : (G.room sign j).start < z.re := hzd.1
  have hcommon : G.commonStart < z.re := by
    rw [← G.common_start sign j]
    exact huj
  have hsh_collar : signedHeight sign z <
      (G.room sign j₀).good z.re + (G.room sign j₀).collarWidth z.re := by
    have := (abs_lt.mp hzc.2).2
    linarith
  have hord₀ := ((G.room sign j₀).ordered z.re hu₀).2.1
  have hsidepos₀ := (G.room sign j₀).side_positive z.re hu₀
  have hnested := G.contours_nested sign j₀ hj₀_lt z.re hcommon
  rw [hj_eq] at hnested
  have hordj := ((G.room sign j).ordered z.re huj).2.1
  have hcolposj := (G.room sign j).collar_positive z.re huj
  have hsideposj := (G.room sign j).side_positive z.re huj
  exact ⟨hzd, by linarith⟩

private theorem expBackground_loss_point (C : PacketCore Tag F n b) (p l : Fin m)
    {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (a : ι) (sign : Bool) {z : ℂ} (hz : z ∈ ((A.test a).geometry.room sign p).domain)
    (word : List (ComplexDerivativeSlot (n + k))) {N : ℕ} (hw : word.length ≤ N)
    {V : ℝ} (hV0 : 0 ≤ V)
    (hjets : ∀ v : List (ComplexDerivativeSlot (n + k)), v.Sublist word →
      logPlusNorm (((E a).backgroundRaw l sign ⟨p.castSucc, 0⟩).jet v z) ≤ V) :
    logPlusNorm (complexIndependentJet word
        (repValue (liftedExp (C.background sign p l)) ((E a).lift sign p) ((A.test a).input z))
        ((A.test a).input z)) ≤
      (N : ℝ) * V + (Real.log (N.factorial : ℝ) + expBgRoomBound W A) := by
  classical
  let g := C.background sign p l
  obtain ⟨_W, r, _hW, hzW, htag, hloc⟩ := ((E a).background sign p l).locally_represented z hz
  have hx : (A.test a).input z ∈ g.domain r := (hloc z ⟨hzW, hz⟩).1
  have htag' : (liftedExp g).tag r = (E a).lift sign p :=
    htag.trans ((E a).background_lift sign p l)
  have hjet : complexIndependentJet word
        (repValue (liftedExp g) ((E a).lift sign p) ((A.test a).input z)) ((A.test a).input z) =
      complexIndependentJet word (fun y => Complex.exp (g.value r y)) ((A.test a).input z) :=
    repValue_jet_of_representative (liftedExp g) ⟨r, hx, htag'⟩ word
  rw [hjet]
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (g.value r) (g.domain r) := g.smooth r
  have hJB : ∀ v, v.Sublist word →
      ‖complexIndependentJet v (g.value r) ((A.test a).input z)‖ ≤ Real.exp V := by
    intro v hv
    have heq : complexIndependentJet v (g.value r) ((A.test a).input z) =
        ((E a).backgroundRaw l sign ⟨p.castSucc, 0⟩).jet v z :=
      ((hloc z ⟨hzW, hz⟩).2 v).symm.trans (((E a).background_zero_value l sign p v z hz).symm)
    rw [heq]
    exact norm_le_exp_of_logPlusNorm (hjets v hv)
  have hExp := jetBound_exp_sublist (g.domain_open r) hSmooth hx
    (Real.one_le_exp hV0) word hw hJB
  have hval' : ‖g.value r ((A.test a).input z)‖ ≤ expBgRoomBound W A := by
    have heq := (hloc z ⟨hzW, hz⟩).2 []
    have hfun : g.value r ((A.test a).input z) = ((E a).background sign p l).jet [] z := heq.symm
    rw [hfun, (E a).background_identity sign p l z hz]
    exact norm_band_background_le_room A a sign p l hz
  have hexp : ‖Complex.exp (g.value r ((A.test a).input z))‖ ≤ Real.exp (expBgRoomBound W A) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr
      ((le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans hval')
  have hnorm : ‖complexIndependentJet word (fun y => Complex.exp (g.value r y))
      ((A.test a).input z)‖ ≤
        (N.factorial : ℝ) * Real.exp ((N : ℝ) * V + expBgRoomBound W A) := by
    have hpow : (Real.exp V) ^ N = Real.exp ((N : ℝ) * V) :=
      (Real.exp_nat_mul V N).symm
    calc
      ‖complexIndependentJet word (fun y => Complex.exp (g.value r y))
          ((A.test a).input z)‖
        ≤ (N.factorial : ℝ) * (Real.exp V) ^ N *
            ‖Complex.exp (g.value r ((A.test a).input z))‖ := hExp
      _ = (N.factorial : ℝ) * Real.exp ((N : ℝ) * V) *
            ‖Complex.exp (g.value r ((A.test a).input z))‖ := by rw [hpow]
      _ ≤ (N.factorial : ℝ) * Real.exp ((N : ℝ) * V) * Real.exp (expBgRoomBound W A) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (N.factorial : ℝ) * (Real.exp ((N : ℝ) * V) * Real.exp (expBgRoomBound W A)) := by
          rw [mul_assoc]
      _ = (N.factorial : ℝ) * Real.exp ((N : ℝ) * V + expBgRoomBound W A) := by
          rw [← Real.exp_add]
  have hB : 0 ≤ (N : ℝ) * V + expBgRoomBound W A := by
    have := expBgRoomBound_nonneg W A
    positivity
  linarith [logPlusNorm_le_factorial_exp hB hnorm]

private theorem lastExpLabelBounds_with_source_controls (C : PacketCore Tag F n b) (p : Fin m) (hp0 : 0 < p.val)
    (hlast : p.val + 1 = m) (l : Fin m) (R : PacketRequest m n k b)
    (W : PacketRequest m n k b) (hW : (lastExpDemand C p l R).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hK : PacketLabelGrowth A E (lastExpDemand C p l R) K) :
    ∃ LB : TailLabelBoundsOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l) A E B
      (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)),
      IndependentDerivatives.TailSourceFactorOutput B LB (1 / 2 : ℝ) := by
  obtain ⟨H₀, hH₀, hg⟩ := hK
  obtain ⟨Hs, hHs_expr, count, prec, P, reserve, hprec, hres0, hres1, hcommon, hreserve, hsrc⟩ :=
    exponentialBandSources C p l (tailRequested p 0 R) W hW.2.2.2.2.2.2.2.2.2.2.1
      hW.2.2.1 ι A E B (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a))
      (fun a sign j α _ => lastExpBandDomain C p l (E a) sign j α)
      (fun a sign w z _ => lastExpEvalRaw_root_jet C p l (E a) sign w z)
      (fun a => lastExpEvalRaw_band_other_jet C p l (E a))
  obtain ⟨leafLossOffset, hleafLoss0, hleafLoss⟩ :=
    lastExpLeaf_uniform_lossOffset C p l hW A
  let N : ℕ := wordBound R
  set start : ℝ := 5040 * A.commonBound + A.commonBound ^ 2 +
    ((W.taylorOrder + 2 : ℝ) * A.commonBound) + 1
  let H : RateThreshold m :=
    ⟨((List.finRange m).map fun j => (RateExpression.logarithm j, start)) ++
      H₀.comparisons ++ B.threshold.comparisons ++ Hs.comparisons⟩
  have hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons :=
    fun e he => List.mem_append_left _ (List.mem_append_right _ he)
  have hHS : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons :=
    fun e he => List.mem_append_right _ he
  have hr₀ : ∀ a u, H.Ready (A.test a).path u → H₀.Ready (A.test a).path u :=
    fun a u hr e he =>
      hr e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  have hrB : ∀ a u, H.Ready (A.test a).path u → B.threshold.Ready (A.test a).path u :=
    fun a u hr e he => hr e (hHB e he)
  have hlog : ∀ a (j : Fin m) u, H.Ready (A.test a).path u →
      start ≤ (A.test a).path.referenceLog j u :=
    fun a j u hr =>
      hr _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))))
  obtain ⟨sources, hcount, hprecs, hpref, hcost, hjoin, horigin⟩ := hsrc H hHB hHS
  let cG : ℝ := expBackgroundGrowthConst N K
  let cS : ℝ := expBackgroundGrowthConst N B.constant
  let c : ℝ := max 1 (max cG (max cS P))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcG : cG ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcS : cS ≤ c :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcP : P ≤ c :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hreqD : ∀ sign, RequestedBackgroundLabel (lastExpDemand C p l R) sign p 0 l :=
    requestedBackgroundLabel_lastExpDemand C p l R
  have hreqW : ∀ sign, RequestedBackgroundLabel W sign p 0 l := by
    intro sign
    obtain ⟨u, hu, h1, h2, h3⟩ := hreqD sign
    exact ⟨u, hW.2.2.2.1 u hu, h1, h2, h3⟩
  have hwordD : ∀ word ∈ (tailRequested p 0 R).derivatives, ∀ v, v.Sublist word →
      v ∈ (lastExpDemand C p l R).derivatives :=
    fun word hw v hv => R.derivatives_sublist word hw v hv
  have hwordW : ∀ word ∈ (tailRequested p 0 R).derivatives, ∀ v, v.Sublist word →
      v ∈ W.derivatives :=
    fun word hw v hv => hW.2.2.1 (hwordD word hw v hv)
  have hzero : logPlusNorm (0 : ℂ) = 0 := by
    unfold logPlusNorm
    simp
  have hfact1 : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hlogFact0 : 0 ≤ Real.log (N.factorial : ℝ) := Real.log_nonneg hfact1
  let lossOff : ℝ := Real.log (N.factorial : ℝ) + expBgRoomBound W A + leafLossOffset
  have hlossOff0 : 0 ≤ lossOff := by
    have := expBgRoomBound_nonneg W A
    linarith
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  let LB : TailLabelBoundsOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l) A E B
      (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)) := by
    refine {
      constant := c
      constant_positive := lt_of_lt_of_le zero_lt_one hc1
      threshold := H
      threshold_expressions := ?_
      threshold_base := hHB
      cap_control := by
        intro i j k hij hjk leading free ε hε
        obtain ⟨U, hU⟩ := A.cap_control i j k hij hjk leading free ε hε
        exact ⟨U, fun q u hu hs => hU q u hu ((sub_le_sub_left back _).trans hs)⟩
      coverage := fun a sign α z time used =>
        lastExpCoverage C p l hW (E a)
          (B.coverage a z ⟨(sub_le_sub_left back _).trans time.1, hrB _ _ time.2⟩) sign α used
      growth := ?_
      side_growth := ?_
      safe_columns := fun a u hu =>
        (lastExpColumn C p hp0 hlast l R W hW A a (E a) hu (hrB a) (hlog a)).mono
          (fun _ h => h) hcS
      sourceCount := count
      sourcePrecision := prec
      sourcePrecision_positive := hprec
      sources := sources
      source_count := hcount
      source_precision := hprecs
      source_prefactor := fun a sign j α ha word hw direction q =>
        (hpref a sign j α ha word hw direction q).trans hcP
      source_cost := hcost
      lossFactor := (N : ℝ)
      lossFactor_nonnegative := Nat.cast_nonneg N
      lossOffset := lossOff
      lossOffset_nonnegative := hlossOff0
      losses := ?_
      join_losses := ?_ }
    · intro e he
      change e ∈ ((List.finRange m).map fun j => (RateExpression.logarithm j, start)) ++
        H₀.comparisons ++ B.threshold.comparisons ++ Hs.comparisons at he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
            obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons j
            exact ⟨t, ht, hte.symm⟩
          · exact hH₀ e he
        · exact B.threshold_expressions e he
      · exact hHs_expr e he
    · intro a sign j α word hw z hall
      have hz : z ∈ ((A.test a).geometry.room sign j).belowSide :=
      (A.test a).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)).room sign j .band hall.1.1
      have hr : H.Ready (A.test a).path z.re := hall.1.2.2
      have hgeom := expBackground_background_le_scale l A a sign j hz (hlog a j z.re hr)
      set Y := (((A.test a).geometry.determination sign j).scale j z).re
      set e := (A.test a).path.enteringExceptional j
      have he0 : 0 ≤ e := enteringExceptional_nonneg j
      by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
      · have hj : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst hlab)
        subst hj
        change logPlusNorm ((lastExpEvalRaw C j l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
        rw [hlab, lastExpEvalRaw_root_jet]
        have hb := expBackground_point_logPlusNorm_le C j l (E a) sign
          (BandRoom.belowSide_subset_domain _ hz) word (length_le_wordBound hw) hgeom.1 he0
          (fun v hv => by
            have hgrow := hg.background_raw_growth a sign j (0 : Space j.val) l (hreqD sign) v
              (hwordD word hw v hv) z hz
                ⟨(sub_le_sub_left back _).trans hall.1.2.1, hr₀ a z.re hr⟩
                ⟨_, lastExpRootUse C j l R sign, rfl, rfl, rfl, Or.inl rfl, hz⟩
            have hKY : K * Y ≤ |K| * Y :=
              mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
            have hKe : K * e ≤ |K| * e :=
              mul_le_mul_of_nonneg_right (le_abs_self K) he0
            linarith)
          hgeom.2
        refine hb.trans ?_
        exact add_le_add (mul_le_mul_of_nonneg_right hcG (zero_le_one.trans hgeom.1))
          (mul_le_mul_of_nonneg_right hcG he0)
      · change logPlusNorm ((lastExpEvalRaw C p l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
        rw [lastExpEvalRaw_band_other_jet C p l (E a) sign j α hlab word z, hzero]
        exact add_nonneg (mul_nonneg (zero_le_one.trans hc1) (zero_le_one.trans hgeom.1))
          (mul_nonneg (zero_le_one.trans hc1) he0)
    · intro a sign j α word hw z hall _
      have hz : z ∈ ((A.test a).geometry.room sign j).fringe :=
      (A.test a).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)).room sign j .fringe hall.1
      have hr : H.Ready (A.test a).path z.re := hall.2.2
      have hzbelow := BandRoom.fringe_subset_belowSide _ hz
      have hgeom := expBackground_background_le_scale l A a sign j hzbelow (hlog a j z.re hr)
      set Y := (((A.test a).geometry.determination sign j).scale j z).re
      by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
      · have hj : j = p := Fin.castSucc_inj.mp (congrArg Sigma.fst hlab)
        subst hj
        change logPlusNorm ((lastExpEvalRaw C j l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
        rw [hlab, lastExpEvalRaw_root_jet]
        have hb := expBackground_point_logPlusNorm_le C j l (E a) sign
          (BandRoom.belowSide_subset_domain _ hzbelow) word (length_le_wordBound hw) hgeom.1 le_rfl
          (fun v hv => by
            have hside := hg.background_raw_side a sign j (0 : Space j.val) l (hreqD sign) v
              (hwordD word hw v hv) z hz
                ⟨(sub_le_sub_left back _).trans hall.2.1, hr₀ a z.re hr⟩
                ⟨_, lastExpRootUse C j l R sign, rfl, rfl, rfl, Or.inl rfl, hzbelow⟩
            have hKY : K * Y ≤ |K| * Y :=
              mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
            linarith)
          hgeom.2
        rw [mul_zero, add_zero] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right hcG (zero_le_one.trans hgeom.1))
      · change logPlusNorm ((lastExpEvalRaw C p l (E a) sign ⟨j.castSucc, α⟩).jet word z) ≤ _
        rw [lastExpEvalRaw_band_other_jet C p l (E a) sign j α hlab word z, hzero]
        exact mul_nonneg (zero_le_one.trans hc1) (zero_le_one.trans hgeom.1)
    · intro eta c hEta hc a sign j z U hz hL hScales sign' α hα word hw hzL
      have room : z ∈ ((A.test a).geometry.room sign j).domain := hz
      set V := eta * U + c
      have hV0 : 0 ≤ V := by
        have h := hScales sign j j le_rfl room
        have := logPlusNorm_nonneg (((A.test a).geometry.determination sign j).scale j z)
        have := abs_nonneg (((A.test a).geometry.determination sign j).scale j z).re
        linarith
      have hNV0 : 0 ≤ (N : ℝ) * V := mul_nonneg (Nat.cast_nonneg N) hV0
      change logPlusNorm ((lastExpEvalRaw C p l (E a) sign' α).jet word z) ≤ (N : ℝ) * V + lossOff
      by_cases h1 : α = ⟨p.castSucc, (0 : Space p.val)⟩
      · subst h1
        have hzp : z ∈ ((A.test a).geometry.room sign' p).domain :=
          TailEvalOn.mem_room_of_mem_lossDomain (α := ⟨p.castSucc, 0⟩) (by simp) hzL
        have below : z ∈ ((A.test a).geometry.room sign' p).belowSide := by
          unfold TailEvalOn.lossDomain at hzL
          rw [dif_pos (show p.castSucc.val < m from p.isLt)] at hzL
          exact hzL.1
        rw [lastExpEvalRaw_root_jet]
        have hb := expBackground_loss_point C p l A E a sign' hzp word
          (length_le_wordBound (R := R) hw) hV0
          (fun v hv => hL.2.1 sign' p 0 l (hreqW sign') v (hwordW word hw v hv)
            ⟨_, hW.2.2.2.1 _ (lastExpRootUse C p l R sign'), rfl, rfl, rfl, Or.inl rfl, below⟩
            ((E a).background_zero_prefix l sign' p hzp))
        dsimp only [N, lossOff] at hb ⊢
        linarith [hleafLoss0]
      · unfold lastExpEvalRaw
        rw [dite_eq_right h1]
        split_ifs with h2
        · have hαR : (sign', α) ∈ tailGrowthLabels R := by
            classical
            apply mem_tailGrowthLabels
            rcases hα.requestedMainLabel with listed | used
            · rcases Finset.mem_union.mp listed with old | root
              · exact Or.inl old
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at root
                rcases root with ⟨_, eq⟩ | ⟨_, eq⟩ <;> exact absurd eq h1
            · exact Or.inr used
          have hlt : p.val < α.1.val := h2.1.symm ▸ p.isLt
          have hcoord : α.2 ⟨p.val, hlt⟩ = labelLeafCoord p α := by
            unfold labelLeafCoord
            rw [dite_eq_left hlt]
          change logPlusNorm (complexIndependentJet word
            (fun y => ((lastExpSeries C p l sign').coef (α.2 ⟨p.val, hlt⟩)).ord.value
              (ordinaryProjection y))
            ((A.test a).input z)) ≤ (N : ℝ) * V + lossOff
          rw [hcoord]
          have hleaf := hleafLoss sign' α hαR word hw a j sign z room
          have := expBgRoomBound_nonneg W A
          dsimp only [N, lossOff]
          linarith [hNV0, hlogFact0]
        · change logPlusNorm (0 : ℂ) ≤ (N : ℝ) * V + lossOff
          rw [hzero]
          linarith [hNV0, hlossOff0]
    · intro eta c hEta hc a j z hJ sign j' α hjj' _ word hw hzj' _
      set V := eta * (A.test a).path.joinCost j z.re + c
      have hV0 : 0 ≤ V := by
        have h := hJ.2.2.2 sign j' j' hjj' le_rfl hzj'
        have := logPlusNorm_nonneg (((A.test a).geometry.determination sign j').scale j' z)
        have := abs_nonneg (((A.test a).geometry.determination sign j').scale j' z).re
        linarith
      have hNV0 : 0 ≤ (N : ℝ) * V := mul_nonneg (Nat.cast_nonneg N) hV0
      change logPlusNorm ((lastExpEvalRaw C p l (E a) sign ⟨j'.castSucc, α⟩).jet word z) ≤
        (N : ℝ) * V + lossOff
      by_cases hlab : (⟨j'.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
      · have hj'p : j' = p := Fin.castSucc_inj.mp (congrArg Sigma.fst hlab)
        subst hj'p
        rw [hlab, lastExpEvalRaw_root_jet]
        have hb := expBackground_loss_point C j' l A E a sign hzj' word
          (length_le_wordBound (R := R) hw) hV0
          (fun v hv => by
            rw [(E a).background_zero_value l sign j' v z hzj']
            exact hJ.2.2.1 sign j' l hjj' v (hwordW word hw v hv) hzj')
        dsimp only [N, lossOff] at hb ⊢
        linarith [hleafLoss0]
      · rw [lastExpEvalRaw_band_other_jet C p l (E a) sign j' α hlab word z, hzero]
        linarith [hNV0, hlossOff0]

  refine ⟨LB, {
    factor_nonnegative := by norm_num
    common_precision := hcommon
    reserve_dominates := ⟨reserve, hreserve, hres1, ?_⟩
    sources_retained := ?_ }⟩
  · intro a sign j α ha word hw direction q r hr
    obtain ⟨s, eq, hm, hs, hj, active, cmp⟩ := hjoin a sign j α ha word hw direction q r hr
    exact ⟨s, eq, hm, hs, hj, fun z hz => active z
      ((A.test a).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)).room sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2, cmp⟩
  · intro a sign j α ha word hw direction q
    obtain ⟨s, hm, hs, hj, mech, cost, prec, lower, active⟩ := horigin a sign j α ha word hw direction q
    exact ⟨s, hm, hs, hj, mech, cost, prec, lower,
      fun z hz => active z
      ((A.test a).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)).room sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2⟩

private theorem lastExpLabelBounds (C : PacketCore Tag F n b) (p : Fin m) (hp0 : 0 < p.val)
    (hlast : p.val + 1 = m) (l : Fin m) (R : PacketRequest m n k b)
    (W : PacketRequest m n k b) (hW : (lastExpDemand C p l R).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hK : PacketLabelGrowth A E (lastExpDemand C p l R) K) :
    Nonempty (TailLabelBoundsOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l) A E B
      (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a))) := by
  obtain ⟨LB, _⟩ := lastExpLabelBounds_with_source_controls C p hp0 hlast l R W hW ι A E B K hK
  exact ⟨LB⟩

/-! ## Section 6a: SubJetBound Calculus and Exponential Taylor Remainder Jets -/

private theorem expJetSplit_mem_ne_nil {d : ℕ} (s₀ : ComplexDerivativeSlot d) :
    ∀ (us vs : List (List (ComplexDerivativeSlot d))),
      vs ∈ expJetSplit s₀ us → (∀ u₀ ∈ us, u₀ ≠ []) → ∀ u ∈ vs, u ≠ [] := by
  intro us
  induction us with
  | nil =>
    intro vs hvs _ _ _
    simp [expJetSplit] at hvs
  | cons u₀ us ih =>
    intro vs hvs hus u hu
    simp only [expJetSplit, List.mem_cons, List.mem_map] at hvs
    rcases hvs with hvs_eq | ⟨rest, hrest, hvs_eq⟩
    · subst hvs_eq
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hmem
      · exact List.cons_ne_nil _ _
      · exact hus u (List.mem_cons_of_mem _ hmem)
    · subst hvs_eq
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hmem
      · exact hus u List.mem_cons_self
      · exact ih rest hrest (fun u' h' => hus u' (List.mem_cons_of_mem _ h')) u hmem

private theorem expJetForm_mem_ne_nil {d : ℕ} :
    ∀ (w : List (ComplexDerivativeSlot d))
      (p : ℂ × List (List (ComplexDerivativeSlot d))), p ∈ expJetForm w →
      ∀ u ∈ p.2, u ≠ [] := by
  intro w
  induction w with
  | nil =>
    intro p hp u hu
    simp only [expJetForm, List.mem_singleton] at hp
    subst hp
    simp at hu
  | cons s₀ ss ih =>
    intro p hp u hu
    simp only [expJetForm, List.mem_flatMap] at hp
    obtain ⟨⟨c, us⟩, hq, hpq⟩ := hp
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpq
    rcases hpq with ⟨vs, hvs, rfl⟩ | rfl
    · exact expJetSplit_mem_ne_nil s₀ us vs hvs (fun u' hu' => ih (c, us) hq u' hu') u hu
    · simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hmem | rfl
      · exact ih (c, us) hq u hmem
      · exact List.cons_ne_nil _ _

private theorem jetBound_exp_sublist_ne_nil {d : ℕ} {h : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
    {x : ComplexSpace d} (hx : x ∈ U) {N : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ N)
    (hhA : ∀ u, u.Sublist w → u ≠ [] → ‖complexIndependentJet u h x‖ ≤ A) :
    ‖complexIndependentJet w (fun y => Complex.exp (h y)) x‖ ≤
      (N.factorial : ℝ) * A ^ N * ‖Complex.exp (h x)‖ := by
  have hdiff : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u h) y :=
    fun u y hy => jet_differentiableAt_local h u U hh hU y hy
  have htermsNat : (expJetForm w).length ≤ N.factorial :=
    (expJetForm_length_le_factorial w).trans (Nat.factorial_le hw)
  have hterms : ((expJetForm w).length : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast htermsNat
  have hterm : ∀ p ∈ expJetForm w,
      ‖p.1‖ * ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod) ≤ A ^ N := by
    intro p hp
    rcases p with ⟨c, us⟩
    have hc : c = 1 := expJetForm_coeff_one_local w (c, us) hp
    have hprod : (us.map fun u => ‖complexIndependentJet u h x‖).prod ≤ A ^ us.length := by
      simpa using (list_prod_le_pow_of_bound (A := A)
        (us.map fun u => ‖complexIndependentJet u h x‖) (by linarith) (by
        intro b hb
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hb
        exact norm_nonneg (complexIndependentJet u h x)) (by
        intro b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        exact hhA u (expJetForm_mem_sublist w (c, us) hp u hu)
          (expJetForm_mem_ne_nil w (c, us) hp u hu)))
    have hpieces : us.length ≤ w.length := expJetForm_piece_count_local w (c, us) hp
    have hpow : A ^ us.length ≤ A ^ N :=
      pow_le_pow_right₀ (by linarith) (hpieces.trans hw)
    rw [hc, norm_one, one_mul]
    exact hprod.trans hpow
  have hsum : ‖expJetEval (expJetForm w) h x‖ ≤ (N.factorial : ℝ) * A ^ N := by
    unfold expJetEval
    calc
      ‖((expJetForm w).map fun (c, us) =>
          c * ((us.map fun u => complexIndependentJet u h x).prod)).sum‖
          ≤ (((expJetForm w).map fun p =>
              ‖p.1 * ((p.2.map fun u => complexIndependentJet u h x).prod)‖).sum) := by
            simpa [List.map_map] using
              (norm_list_sum_le_map (expJetForm w)
                (fun p => p.1 * ((p.2.map fun u => complexIndependentJet u h x).prod)))
      _ ≤ (((expJetForm w).map fun _ => A ^ N).sum) := by
            apply list_sum_le_sum_map
            intro p hp
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_left
              (norm_list_prod_le_local p.2 (fun u => complexIndependentJet u h x))
              (norm_nonneg p.1)).trans (hterm p hp)
      _ = ((expJetForm w).length : ℝ) * A ^ N := list_sum_map_const (expJetForm w) (A ^ N)
      _ ≤ (N.factorial : ℝ) * A ^ N :=
        mul_le_mul_of_nonneg_right hterms (pow_nonneg (by linarith) N)
  rw [expJetForm_correct w h U hU hdiff x hx, norm_mul]
  exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)

private def SubJetBound {d : ℕ} (F : ComplexSpace d → ℂ) (x : ComplexSpace d)
    (w : List (ComplexDerivativeSlot d)) (M : ℝ) : Prop :=
  ∀ u, u.Sublist w → ‖complexIndependentJet u F x‖ ≤ M

private theorem SubJetBound.nonneg {d : ℕ} {F : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {w : List (ComplexDerivativeSlot d)} {M : ℝ} (h : SubJetBound F x w M) : 0 ≤ M :=
  (norm_nonneg (complexIndependentJet [] F x)).trans (h [] (List.nil_sublist w))

private theorem SubJetBound.mono {d : ℕ} {F : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {w : List (ComplexDerivativeSlot d)} {M₁ M₂ : ℝ}
    (h : SubJetBound F x w M₁) (hM : M₁ ≤ M₂) : SubJetBound F x w M₂ :=
  fun u hu => (h u hu).trans hM

private theorem SubJetBound.sublist {d : ℕ} {F : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {w₁ w₂ : List (ComplexDerivativeSlot d)} {M : ℝ}
    (h : SubJetBound F x w₂ M) (hw : w₁.Sublist w₂) : SubJetBound F x w₁ M :=
  fun u hu => h u (hu.trans hw)

private theorem SubJetBound.value_le {d : ℕ} {F : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {w : List (ComplexDerivativeSlot d)} {M : ℝ} (h : SubJetBound F x w M) : ‖F x‖ ≤ M :=
  h [] (List.nil_sublist w)

open Filter in
open scoped Topology in
private theorem independentJet_congr_nhds {d : ℕ} {F G : ComplexSpace d → ℂ}
    (u : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hFG : F =ᶠ[𝓝 x] G) :
    complexIndependentJet u F x = complexIndependentJet u G x := by
  induction u generalizing x with
  | nil => exact hFG.self_of_nhds
  | cons slot rest ih =>
    obtain ⟨j, imag⟩ := slot
    have hev : (fun y => complexIndependentJet rest F y) =ᶠ[𝓝 x]
        (fun y => complexIndependentJet rest G y) := by
      obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hFG
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      exact ih (eventuallyEq_of_mem (hU_open.mem_nhds hy) fun z hz => hU_sub hz)
    change fderiv ℝ (complexIndependentJet rest F) x _ =
      fderiv ℝ (complexIndependentJet rest G) x _
    rw [hev.fderiv_eq]

open Filter in
open scoped Topology in
private theorem SubJetBound.congr_nhds {d : ℕ} {F G : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {w : List (ComplexDerivativeSlot d)} {M : ℝ}
    (hFG : F =ᶠ[𝓝 x] G) (h : SubJetBound F x w M) : SubJetBound G x w M := by
  intro u hu
  rw [← independentJet_congr_nhds u hFG]
  exact h u hu

private def jetPartitions {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | s :: rest =>
      ((jetPartitions rest).map fun p => (s :: p.1, p.2)) ++
        ((jetPartitions rest).map fun p => (p.1, s :: p.2))

private theorem length_jetPartitions {α : Type*} (w : List α) :
    (jetPartitions w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    simp only [jetPartitions, List.length_append, List.length_map, ih, List.length_cons, pow_succ]
    omega

private theorem jetPartitions_sublist {α : Type*} :
    ∀ (w : List α) (p : List α × List α),
      p ∈ jetPartitions w → p.1.Sublist w ∧ p.2.Sublist w := by
  intro w
  induction w with
  | nil =>
    intro p hp
    simp only [jetPartitions, List.mem_singleton] at hp
    subst hp
    exact ⟨List.Sublist.refl [], List.Sublist.refl []⟩
  | cons s rest ih =>
    intro p hp
    simp only [jetPartitions, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨h1, h2⟩ := ih q hq
      exact ⟨h1.cons_cons s, h2.cons s⟩
    · obtain ⟨h1, h2⟩ := ih q hq
      exact ⟨h1.cons s, h2.cons_cons s⟩

private theorem independentJet_mul {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {F G : ComplexSpace d → ℂ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) :
    ∀ (w : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}, x ∈ U →
      complexIndependentJet w (fun y => F y * G y) x =
        ((jetPartitions w).map fun p =>
          complexIndependentJet p.1 F x * complexIndependentJet p.2 G x).sum := by
  intro w
  induction w with
  | nil =>
    intro x _
    simp [jetPartitions, complexIndependentJet]
  | cons slot rest ih =>
    intro x hx
    obtain ⟨j, imag⟩ := slot
    set dir : ComplexSpace d := Pi.single j (if imag then Complex.I else (1 : ℂ))
    have hcongr :
        (fun y => complexIndependentJet rest (fun z => F z * G z) y) =ᶠ[nhds x]
          (fun y => ((jetPartitions rest).map fun p =>
            complexIndependentJet p.1 F y * complexIndependentJet p.2 G y).sum) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (fun y hy => ih hy)
    have hdiff_term : ∀ p ∈ jetPartitions rest,
        DifferentiableAt ℝ
          (fun y => complexIndependentJet p.1 F y * complexIndependentJet p.2 G y) x := by
      intro p _
      exact (jet_differentiableAt_local F p.1 U hF hU x hx).mul
        (jet_differentiableAt_local G p.2 U hG hU x hx)
    change fderiv ℝ (fun y => complexIndependentJet rest (fun z => F z * G z) y) x dir = _
    rw [Filter.EventuallyEq.fderiv_eq hcongr,
      fderiv_mapped_sum_expBg (jetPartitions rest)
        (fun p y => complexIndependentJet p.1 F y * complexIndependentJet p.2 G y) x dir hdiff_term]
    have hterm_eq : ∀ p ∈ jetPartitions rest,
        fderiv ℝ (fun y => complexIndependentJet p.1 F y * complexIndependentJet p.2 G y) x dir =
          complexIndependentJet ((j, imag) :: p.1) F x * complexIndependentJet p.2 G x +
            complexIndependentJet p.1 F x * complexIndependentJet ((j, imag) :: p.2) G x := by
      intro p _
      have hdF := jet_differentiableAt_local F p.1 U hF hU x hx
      have hdG := jet_differentiableAt_local G p.2 U hG hU x hx
      have hmul := fderiv_mul hdF hdG
      have happ := congrArg (fun L : ComplexSpace d →L[ℝ] ℂ => L dir) hmul
      simp only [add_apply, smul_apply, smul_eq_mul] at happ
      change fderiv ℝ ((fun y => complexIndependentJet p.1 F y) *
          (fun y => complexIndependentJet p.2 G y)) x dir = _
      rw [happ]
      change complexIndependentJet p.1 F x * complexIndependentJet ((j, imag) :: p.2) G x +
        complexIndependentJet p.2 G x * complexIndependentJet ((j, imag) :: p.1) F x = _
      ring
    rw [list_sum_congr (jetPartitions rest) _ _ hterm_eq]
    rw [show jetPartitions ((j, imag) :: rest) =
      ((jetPartitions rest).map fun p => ((j, imag) :: p.1, p.2)) ++
        ((jetPartitions rest).map fun p => (p.1, (j, imag) :: p.2)) from rfl]
    clear hcongr hdiff_term hterm_eq ih
    induction (jetPartitions rest) with
    | nil => simp
    | cons p ps ihps =>
      simp only [List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, List.map_map, Function.comp_def] at ihps ⊢
      rw [ihps]
      ring

private theorem independentJet_add {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {F G : ComplexSpace d → ℂ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) :
    ∀ (w : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}, x ∈ U →
      complexIndependentJet w (fun y => F y + G y) x =
        complexIndependentJet w F x + complexIndependentJet w G x := by
  intro w
  induction w with
  | nil => intro x _; rfl
  | cons slot rest ih =>
    intro x hx
    obtain ⟨j, imag⟩ := slot
    set dir : ComplexSpace d := Pi.single j (if imag then Complex.I else (1 : ℂ))
    have hcongr :
        (fun y => complexIndependentJet rest (fun z => F z + G z) y) =ᶠ[nhds x]
          (fun y => complexIndependentJet rest F y + complexIndependentJet rest G y) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (fun y hy => ih hy)
    have hdF := jet_differentiableAt_local F rest U hF hU x hx
    have hdG := jet_differentiableAt_local G rest U hG hU x hx
    change fderiv ℝ (fun y => complexIndependentJet rest (fun z => F z + G z) y) x dir = _
    rw [Filter.EventuallyEq.fderiv_eq hcongr, fderiv_fun_add hdF hdG, add_apply]
    rfl

private theorem independentJet_sub {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {F G : ComplexSpace d → ℂ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) :
    ∀ (w : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}, x ∈ U →
      complexIndependentJet w (fun y => F y - G y) x =
        complexIndependentJet w F x - complexIndependentJet w G x := by
  intro w
  induction w with
  | nil => intro x _; rfl
  | cons slot rest ih =>
    intro x hx
    obtain ⟨j, imag⟩ := slot
    set dir : ComplexSpace d := Pi.single j (if imag then Complex.I else (1 : ℂ))
    have hcongr :
        (fun y => complexIndependentJet rest (fun z => F z - G z) y) =ᶠ[nhds x]
          (fun y => complexIndependentJet rest F y - complexIndependentJet rest G y) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (fun y hy => ih hy)
    have hdF := jet_differentiableAt_local F rest U hF hU x hx
    have hdG := jet_differentiableAt_local G rest U hG hU x hx
    change fderiv ℝ (fun y => complexIndependentJet rest (fun z => F z - G z) y) x dir = _
    rw [Filter.EventuallyEq.fderiv_eq hcongr, fderiv_fun_sub hdF hdG, sub_apply]
    rfl

private theorem independentJet_const_mul {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (c : ℂ) {F : ComplexSpace d → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    ∀ (w : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}, x ∈ U →
      complexIndependentJet w (fun y => c * F y) x = c * complexIndependentJet w F x := by
  intro w
  induction w with
  | nil => intro x _; rfl
  | cons slot rest ih =>
    intro x hx
    obtain ⟨j, imag⟩ := slot
    set dir : ComplexSpace d := Pi.single j (if imag then Complex.I else (1 : ℂ))
    have hcongr :
        (fun y => complexIndependentJet rest (fun z => c * F z) y) =ᶠ[nhds x]
          (fun y => c * complexIndependentJet rest F y) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (fun y hy => ih hy)
    have hdF := jet_differentiableAt_local F rest U hF hU x hx
    change fderiv ℝ (fun y => complexIndependentJet rest (fun z => c * F z) y) x dir = _
    rw [Filter.EventuallyEq.fderiv_eq hcongr, fderiv_const_mul hdF, smul_apply, smul_eq_mul]
    rfl

private theorem independentJet_zero {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) : complexIndependentJet w (fun _ => (0 : ℂ)) x = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons slot rest ih =>
    obtain ⟨j, imag⟩ := slot
    have hcongr : (fun y => complexIndependentJet rest (fun _ => (0 : ℂ)) y) = fun _ => 0 := by
      funext y; exact ih y
    change fderiv ℝ (fun y => complexIndependentJet rest (fun _ => (0 : ℂ)) y) x _ = 0
    rw [hcongr]
    simp

private theorem independentJet_const_ne_nil {d : ℕ} (c : ℂ)
    (slot : ComplexDerivativeSlot d) (rest : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet (slot :: rest) (fun _ => c) x = 0 := by
  induction rest generalizing slot x with
  | nil =>
    obtain ⟨j, imag⟩ := slot
    simp [complexIndependentJet]
  | cons s2 r2 ih =>
    obtain ⟨j, imag⟩ := slot
    have hcongr : (fun y => complexIndependentJet (s2 :: r2) (fun _ => c) y) = fun _ => 0 := by
      funext y
      exact ih s2 y
    change fderiv ℝ (fun y => complexIndependentJet (s2 :: r2) (fun _ => c) y) x _ = 0
    rw [hcongr]
    simp

private theorem norm_listSum_le {α : Type*} (l : List α) (f : α → ℂ) (B : ℝ) (_hB : 0 ≤ B)
    (hf : ∀ a ∈ l, ‖f a‖ ≤ B) : ‖(l.map f).sum‖ ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := hf a List.mem_cons_self
    have hl := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    calc
      ‖f a + (l.map f).sum‖ ≤ ‖f a‖ + ‖(l.map f).sum‖ := norm_add_le _ _
      _ ≤ B + (l.length : ℝ) * B := add_le_add ha hl
      _ = ((l.length : ℝ) + 1) * B := by ring

private theorem norm_independentJet_mul_le {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {F G : ComplexSpace d → ℂ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    {x : ComplexSpace d} (hx : x ∈ U) (w : List (ComplexDerivativeSlot d))
    {MF MG : ℝ} (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG)
    (hbF : ∀ u, u.Sublist w → ‖complexIndependentJet u F x‖ ≤ MF)
    (hbG : ∀ u, u.Sublist w → ‖complexIndependentJet u G x‖ ≤ MG) :
    ‖complexIndependentJet w (fun y => F y * G y) x‖ ≤
      ((2 : ℝ) ^ w.length) * MF * MG := by
  rw [independentJet_mul hU hF hG w hx]
  have hlen : ((jetPartitions w).length : ℝ) = (2 : ℝ) ^ w.length := by
    rw [length_jetPartitions]
    push_cast
    rfl
  have hterm : ∀ p ∈ jetPartitions w,
      ‖complexIndependentJet p.1 F x * complexIndependentJet p.2 G x‖ ≤ MF * MG := by
    intro p hp
    obtain ⟨h1, h2⟩ := jetPartitions_sublist w p hp
    rw [norm_mul]
    exact mul_le_mul (hbF p.1 h1) (hbG p.2 h2) (norm_nonneg _) hMF0
  have hsum := norm_listSum_le (jetPartitions w)
    (fun p => complexIndependentJet p.1 F x * complexIndependentJet p.2 G x)
    (MF * MG) (mul_nonneg hMF0 hMG0) hterm
  rw [hlen] at hsum
  linarith

private theorem subJetBound_zero {d : ℕ} (x : ComplexSpace d)
    (w : List (ComplexDerivativeSlot d)) :
    SubJetBound (fun _ => (0 : ℂ)) x w 0 := by
  intro u _
  rw [independentJet_zero]
  simp

private theorem subJetBound_const {d : ℕ} (c : ℂ) (x : ComplexSpace d)
    (w : List (ComplexDerivativeSlot d)) :
    SubJetBound (fun _ => c) x w ‖c‖ := by
  intro u _
  cases u with
  | nil => simp [complexIndependentJet]
  | cons slot rest =>
    rw [independentJet_const_ne_nil c slot rest x, norm_zero]
    exact norm_nonneg c

private theorem subJetBound_add {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {F G : ComplexSpace d → ℂ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)}
    {MF MG : ℝ} (bF : SubJetBound F x w MF) (bG : SubJetBound G x w MG) :
    SubJetBound (fun y => F y + G y) x w (MF + MG) := by
  intro u hu
  rw [independentJet_add hU hF hG u hx]
  exact (norm_add_le _ _).trans (add_le_add (bF u hu) (bG u hu))

private theorem subJetBound_sub {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {F G : ComplexSpace d → ℂ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)}
    {MF MG : ℝ} (bF : SubJetBound F x w MF) (bG : SubJetBound G x w MG) :
    SubJetBound (fun y => F y - G y) x w (MF + MG) := by
  intro u hu
  rw [independentJet_sub hU hF hG u hx]
  exact (norm_sub_le _ _).trans (add_le_add (bF u hu) (bG u hu))

private theorem subJetBound_const_mul {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (c : ℂ) {F : ComplexSpace d → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)}
    {MF : ℝ} (bF : SubJetBound F x w MF) :
    SubJetBound (fun y => c * F y) x w (‖c‖ * MF) := by
  intro u hu
  rw [independentJet_const_mul hU c hF u hx, norm_mul]
  exact mul_le_mul_of_nonneg_left (bF u hu) (norm_nonneg c)

private theorem subJetBound_mul {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {F G : ComplexSpace d → ℂ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)}
    {MF MG : ℝ} (bF : SubJetBound F x w MF) (bG : SubJetBound G x w MG) :
    SubJetBound (fun y => F y * G y) x w (((2 : ℝ) ^ w.length) * MF * MG) := by
  intro u hu
  have h1 := norm_independentJet_mul_le hU hF hG hx u bF.nonneg bG.nonneg
    (fun v hv => bF v (hv.trans hu)) (fun v hv => bG v (hv.trans hu))
  have hpow : (2 : ℝ) ^ u.length ≤ (2 : ℝ) ^ w.length :=
    pow_le_pow_right₀ (by norm_num) hu.length_le
  have hMFG : 0 ≤ MF * MG := mul_nonneg bF.nonneg bG.nonneg
  calc
    ‖complexIndependentJet u (fun y => F y * G y) x‖ ≤ (2 : ℝ) ^ u.length * MF * MG := h1
    _ = (2 : ℝ) ^ u.length * (MF * MG) := by ring
    _ ≤ (2 : ℝ) ^ w.length * (MF * MG) := mul_le_mul_of_nonneg_right hpow hMFG
    _ = (2 : ℝ) ^ w.length * MF * MG := by ring

private theorem subJetBound_finset_sum {α : Type*} [DecidableEq α] {d : ℕ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (s : Finset α) (f : α → ComplexSpace d → ℂ) (M : α → ℝ)
    (hf : ∀ a ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f a) U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)}
    (hb : ∀ a ∈ s, SubJetBound (f a) x w (M a)) :
    SubJetBound (fun y => ∑ a ∈ s, f a y) x w (∑ a ∈ s, M a) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using subJetBound_zero x w
  | @insert a s ha ih =>
    have hfa : ContDiffOn ℝ (⊤ : ℕ∞) (f a) U := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b ∈ s, f b y) U :=
      ContDiffOn.sum fun b hb_mem => hf b (Finset.mem_insert_of_mem hb_mem)
    have hba : SubJetBound (f a) x w (M a) := hb a (Finset.mem_insert_self a s)
    have hbs : SubJetBound (fun y => ∑ b ∈ s, f b y) x w (∑ b ∈ s, M b) :=
      ih (fun b hb_mem => hf b (Finset.mem_insert_of_mem hb_mem))
         (fun b hb_mem => hb b (Finset.mem_insert_of_mem hb_mem))
    have hadd := subJetBound_add hU hfa hfs hx hba hbs
    simpa [Finset.sum_insert ha] using hadd

private theorem subJetBound_exp {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {F : ComplexSpace d → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)}
    {N : ℕ} (hw : w.length ≤ N) {A : ℝ} (hA : 1 ≤ A)
    (bF : SubJetBound F x w A) :
    SubJetBound (fun y => Complex.exp (F y)) x w
      ((N.factorial : ℝ) * A ^ N * ‖Complex.exp (F x)‖) := by
  intro u hu
  exact jetBound_exp_sublist hU hF hx hA u (hu.length_le.trans hw)
    (fun v hv => bF v (hv.trans hu))

private theorem subJetBound_exp_ne_nil {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {F : ComplexSpace d → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)}
    {N : ℕ} (hw : w.length ≤ N) {A : ℝ} (hA : 1 ≤ A)
    (bF : ∀ u, u.Sublist w → u ≠ [] → ‖complexIndependentJet u F x‖ ≤ A) :
    SubJetBound (fun y => Complex.exp (F y)) x w
      ((N.factorial : ℝ) * A ^ N * ‖Complex.exp (F x)‖) := by
  intro u hu
  exact jetBound_exp_sublist_ne_nil hU hF hx hA u (hu.length_le.trans hw)
    (fun v hv hne => bF v (hv.trans hu) hne)

private theorem exponentialTaylor_smooth (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (exponentialTaylor N) := by
  unfold exponentialTaylor
  exact ContDiff.sum fun k _ => (contDiff_id.pow k).div_const (k.factorial : ℂ)

private theorem exponentialTaylor_coeff_deriv (k : ℕ) (z : ℂ) :
    ((k + 1 : ℕ) : ℂ) * z ^ k / (((k + 1).factorial : ℕ) : ℂ) =
      z ^ k / (k.factorial : ℂ) := by
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  exact mul_div_mul_left (z ^ k) (k.factorial : ℂ) hk1

private theorem hasDerivAt_exponentialTaylor (N : ℕ) (z : ℂ) :
    HasDerivAt (exponentialTaylor (N + 1)) (exponentialTaylor N z) z := by
  unfold exponentialTaylor
  have hterm : ∀ k ∈ Finset.range (N + 1),
      HasDerivAt (fun w : ℂ => w ^ k / (k.factorial : ℂ))
        ((k : ℂ) * z ^ (k - 1) / (k.factorial : ℂ)) z :=
    fun k _ => (hasDerivAt_pow k z).div_const (k.factorial : ℂ)
  have hsum := HasDerivAt.sum hterm
  have hfn : (∑ i ∈ Finset.range (N + 1), fun w : ℂ => w ^ i / (i.factorial : ℂ)) =
      fun w : ℂ => ∑ i ∈ Finset.range (N + 1), w ^ i / (i.factorial : ℂ) := by
    funext w
    simp
  rw [hfn] at hsum
  have hval : (∑ k ∈ Finset.range (N + 1), (k : ℂ) * z ^ (k - 1) / (k.factorial : ℂ)) =
      ∑ k ∈ Finset.range N, z ^ k / (k.factorial : ℂ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact exponentialTaylor_coeff_deriv k z
  rw [hval] at hsum
  exact hsum

private theorem fderiv_exponentialTaylor_comp {d : ℕ} (N : ℕ)
    {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => exponentialTaylor (N + 1) (f y)) x =
      exponentialTaylor N (f x) • fderiv ℝ f x := by
  have h1 : HasFDerivAt (exponentialTaylor (N + 1))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) (exponentialTaylor N (f x))) (f x) :=
    (hasDerivAt_exponentialTaylor N (f x)).hasFDerivAt.restrictScalars ℝ
  have hcomp := (h1.comp x hf.hasFDerivAt).fderiv
  change fderiv ℝ (exponentialTaylor (N + 1) ∘ f) x = _
  rw [hcomp]
  ext v
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]

private theorem independentJet_exp_sub_taylor_slot {d : ℕ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) {f : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (N : ℕ) (s : ComplexDerivativeSlot d) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet [s] (fun y => Complex.exp (f y) - exponentialTaylor N (f y)) x =
      (Complex.exp (f x) - exponentialTaylor (N - 1) (f x)) *
        complexIndependentJet [s] f x := by
  obtain ⟨j, imag⟩ := s
  set dir : ComplexSpace d := Pi.single j (if imag then Complex.I else (1 : ℂ))
  have hdf : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdexp : DifferentiableAt ℝ (fun y => Complex.exp (f y)) x := hdf.cexp
  have hexp_fderiv : fderiv ℝ (fun y => Complex.exp (f y)) x dir =
      Complex.exp (f x) * complexIndependentJet [(j, imag)] f x := by
    have h1 : HasFDerivAt (fun y => Complex.exp (f y))
        (Complex.exp (f x) • fderiv ℝ f x) x := hdf.hasFDerivAt.cexp
    rw [h1.fderiv, smul_apply, smul_eq_mul]
    rfl
  cases N with
  | zero =>
    have h0 : exponentialTaylor 0 = fun _ => 0 := by
      funext z; simp [exponentialTaylor]
    change fderiv ℝ (fun y => Complex.exp (f y) - exponentialTaylor 0 (f y)) x dir = _
    simp only [h0, sub_zero, Nat.zero_sub]
    exact hexp_fderiv
  | succ N' =>
    have hdtaylor : DifferentiableAt ℝ (fun y => exponentialTaylor (N' + 1) (f y)) x :=
      ((exponentialTaylor_smooth (N' + 1)).contDiffAt.differentiableAt (by simp)).comp x hdf
    change fderiv ℝ (fun y => Complex.exp (f y) - exponentialTaylor (N' + 1) (f y)) x dir = _
    rw [fderiv_fun_sub hdexp hdtaylor, sub_apply, hexp_fderiv,
      fderiv_exponentialTaylor_comp N' hdf, smul_apply, smul_eq_mul]
    simp only [Nat.add_sub_cancel]
    change Complex.exp (f x) * complexIndependentJet [(j, imag)] f x -
        exponentialTaylor N' (f x) * complexIndependentJet [(j, imag)] f x = _
    ring

private theorem sublist_append_singleton {α : Type*} {u w : List α} {s : α}
    (h : u.Sublist (w ++ [s])) :
    u.Sublist w ∨ ∃ u', u'.Sublist w ∧ u = u' ++ [s] := by
  induction w generalizing u with
  | nil =>
    simp only [List.nil_append, List.sublist_singleton] at h
    rcases h with rfl | rfl
    · exact Or.inl (List.Sublist.refl [])
    · exact Or.inr ⟨[], List.Sublist.refl [], rfl⟩
  | cons a w ih =>
    simp only [List.cons_append] at h
    cases h with
    | cons _ h' =>
      rcases ih h' with h1 | ⟨u', hu', rfl⟩
      · exact Or.inl (h1.cons a)
      · exact Or.inr ⟨u', hu'.cons a, rfl⟩
    | cons_cons _ h' =>
      rcases ih h' with h1 | ⟨u', hu', rfl⟩
      · exact Or.inl (h1.cons_cons a)
      · exact Or.inr ⟨a :: u', hu'.cons_cons a, rfl⟩

private theorem subJetBound_exp_sub_taylor {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)}
    (D : ℕ) {M : ℝ} (hM : 0 ≤ M) (bf : SubJetBound f x w M) :
    SubJetBound (fun y => Complex.exp (f y) - exponentialTaylor D (f y)) x w
      (((2 : ℝ) ^ (w.length ^ 2)) * (max 1 M) ^ w.length * M ^ D * Real.exp M) := by
  induction w using List.reverseRecOn generalizing D with
  | nil =>
    intro u hu
    rw [List.sublist_nil.mp hu]
    change ‖Complex.exp (f x) - exponentialTaylor D (f x)‖ ≤ _
    have hfx : ‖f x‖ ≤ M := bf.value_le
    have hrem := exponentialTaylor_remainder D (f x)
    have hpow : ‖f x‖ ^ D ≤ M ^ D := pow_le_pow_left₀ (norm_nonneg _) hfx D
    have hexp : Real.exp ‖f x‖ ≤ Real.exp M := Real.exp_le_exp.mpr hfx
    have hmul : ‖f x‖ ^ D * Real.exp ‖f x‖ ≤ M ^ D * Real.exp M :=
      mul_le_mul hpow hexp (Real.exp_nonneg _) (pow_nonneg hM D)
    simpa using hrem.trans hmul
  | append_singleton w s ih =>
    have bfw : SubJetBound f x w M := bf.sublist (List.sublist_append_left w [s])
    have ihD := ih D bfw
    have ihD1 := ih (D - 1) bfw
    have hR_smooth : ∀ K, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => Complex.exp (f y) - exponentialTaylor K (f y)) U :=
      fun K => hf.cexp.sub ((exponentialTaylor_smooth K).comp_contDiffOn hf)
    have hslot_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => complexIndependentJet [s] f y) U :=
      independentJet_smooth hU hf [s]
    have bslot : SubJetBound (fun y => complexIndependentJet [s] f y) x w M := by
      intro u hu
      have happ := congrFun (independentJet_append u [s] f) x
      change ‖complexIndependentJet u (complexIndependentJet [s] f) x‖ ≤ M
      rw [happ]
      exact bf (u ++ [s]) (List.Sublist.append hu (List.Sublist.refl [s]))
    have bprod := subJetBound_mul hU (hR_smooth (D - 1)) hslot_smooth hx ihD1 bslot
    intro u hu
    have h1max : 1 ≤ max 1 M := le_max_left 1 M
    have h0max : 0 ≤ max 1 M := by linarith
    rcases sublist_append_singleton hu with huw | ⟨u', hu'w, rfl⟩
    · have hpow2 : (2 : ℝ) ^ (w.length ^ 2) ≤ (2 : ℝ) ^ ((w ++ [s]).length ^ 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        simp only [List.length_append, List.length_singleton]
        exact Nat.pow_le_pow_left (Nat.le_succ _) 2
      have hpowM : (max 1 M) ^ w.length ≤ (max 1 M) ^ (w ++ [s]).length := by
        apply pow_le_pow_right₀ h1max
        simp
      have h12 : (2 : ℝ) ^ (w.length ^ 2) * (max 1 M) ^ w.length ≤
          (2 : ℝ) ^ ((w ++ [s]).length ^ 2) * (max 1 M) ^ (w ++ [s]).length :=
        mul_le_mul hpow2 hpowM (pow_nonneg h0max _) (by positivity)
      exact (ihD u huw).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h12 (pow_nonneg hM D)) (Real.exp_nonneg M))
    · have happ := congrFun
        (independentJet_append u' [s] (fun y => Complex.exp (f y) - exponentialTaylor D (f y))) x
      rw [← happ]
      have hcongr : (fun y => complexIndependentJet [s]
            (fun z => Complex.exp (f z) - exponentialTaylor D (f z)) y) =ᶠ[nhds x]
          (fun y => (Complex.exp (f y) - exponentialTaylor (D - 1) (f y)) *
            complexIndependentJet [s] f y) :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
          (fun y hy => independentJet_exp_sub_taylor_slot hU hf D s hy)
      have hb' := (bprod.congr_nhds hcongr.symm) u' hu'w
      have h2pow : (2 : ℝ) ^ w.length * (2 : ℝ) ^ (w.length ^ 2) ≤
          (2 : ℝ) ^ ((w ++ [s]).length ^ 2) := by
        rw [← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        simp only [List.length_append, List.length_singleton]
        calc
          w.length + w.length ^ 2 ≤ w.length ^ 2 + 2 * w.length + 1 := by omega
          _ = (w.length + 1) ^ 2 := by ring
      have hMD : M ^ (D - 1) * M ≤ (max 1 M) * M ^ D := by
        cases D with
        | zero =>
          simp only [Nat.zero_sub, pow_zero, one_mul, mul_one]
          exact le_max_right 1 M
        | succ D' =>
          simp only [Nat.add_sub_cancel, ← pow_succ]
          exact le_mul_of_one_le_left (pow_nonneg hM (D' + 1)) h1max
      have hstep :
          (2 : ℝ) ^ w.length *
            ((2 : ℝ) ^ (w.length ^ 2) * (max 1 M) ^ w.length * M ^ (D - 1) * Real.exp M) * M ≤
          (2 : ℝ) ^ ((w ++ [s]).length ^ 2) * (max 1 M) ^ (w ++ [s]).length * M ^ D *
            Real.exp M := by
        have hlen : (w ++ [s]).length = w.length + 1 := by simp
        have hfactor :
            ((2 : ℝ) ^ w.length * (2 : ℝ) ^ (w.length ^ 2)) *
              (max 1 M) ^ w.length * (M ^ (D - 1) * M) ≤
            (2 : ℝ) ^ ((w ++ [s]).length ^ 2) * (max 1 M) ^ w.length * ((max 1 M) * M ^ D) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right h2pow (pow_nonneg h0max _)
          · exact hMD
          · exact mul_nonneg (pow_nonneg hM _) hM
          · exact mul_nonneg (by positivity) (pow_nonneg h0max _)
        calc
          (2 : ℝ) ^ w.length *
              ((2 : ℝ) ^ (w.length ^ 2) * (max 1 M) ^ w.length * M ^ (D - 1) * Real.exp M) * M =
            (((2 : ℝ) ^ w.length * (2 : ℝ) ^ (w.length ^ 2)) *
              (max 1 M) ^ w.length * (M ^ (D - 1) * M)) * Real.exp M := by ring
          _ ≤ ((2 : ℝ) ^ ((w ++ [s]).length ^ 2) * (max 1 M) ^ w.length *
              ((max 1 M) * M ^ D)) * Real.exp M :=
            mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg M)
          _ = (2 : ℝ) ^ ((w ++ [s]).length ^ 2) * (max 1 M) ^ (w ++ [s]).length * M ^ D *
              Real.exp M := by rw [hlen, pow_succ]; ring
      exact hb'.trans hstep

private theorem subJetBound_exp_sub_one {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)}
    {M : ℝ} (hM : 0 ≤ M) (bf : SubJetBound f x w M) :
    SubJetBound (fun y => Complex.exp (f y) - 1) x w
      (((2 : ℝ) ^ (w.length ^ 2)) * (max 1 M) ^ w.length * M * Real.exp M) := by
  have h1 : (fun y => Complex.exp (f y) - 1) =
      fun y => Complex.exp (f y) - exponentialTaylor 1 (f y) := by
    funext y
    simp [exponentialTaylor]
  rw [h1]
  simpa using subJetBound_exp_sub_taylor hU hf hx 1 hM bf

/-! ## Section 6b: Leaf Weights and Partial Sums of Leaf Series -/

private def leafWeight (C : PacketCore Tag F n b) (sign : Bool) (p : Fin m)
    (w_log : (C.logarithm sign p p).Representative) (a : ℝ) (y : ComplexSpace (n + k)) : ℂ :=
  Complex.exp (-(a : ℂ) * Complex.exp ((C.logarithm sign p p).value w_log y))

private def leafPartialSum {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    (S : LeafSeries C p l sign) (w_log : (C.logarithm sign p p).Representative)
    (c : ℝ) (y : ComplexSpace (n + k)) : ℂ :=
  ∑ a ∈ S.terms c, leafWeight C sign p w_log a y * (S.coef a).ord.value (ordinaryProjection y)

private theorem leafWeight_zero (C : PacketCore Tag F n b) (sign : Bool) (p : Fin m)
    (w_log : (C.logarithm sign p p).Representative) (y : ComplexSpace (n + k)) :
    leafWeight C sign p w_log 0 y = 1 := by
  simp [leafWeight]

private theorem leafWeight_add (C : PacketCore Tag F n b) (sign : Bool) (p : Fin m)
    (w_log : (C.logarithm sign p p).Representative) (a₁ a₂ : ℝ) (y : ComplexSpace (n + k)) :
    leafWeight C sign p w_log (a₁ + a₂) y =
      leafWeight C sign p w_log a₁ y * leafWeight C sign p w_log a₂ y := by
  unfold leafWeight
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem leafWeight_smooth (C : PacketCore Tag F n b) (sign : Bool) (p : Fin m)
    (w_log : (C.logarithm sign p p).Representative) (a : ℝ)
    {U : Set (ComplexSpace (n + k))} (hU : U ⊆ (C.logarithm sign p p).domain w_log) :
    ContDiffOn ℝ (⊤ : ℕ∞) (leafWeight C sign p w_log a) U := by
  unfold leafWeight
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) ((C.logarithm sign p p).value w_log) U :=
    ((C.logarithm sign p p).smooth w_log).mono hU
  exact (contDiffOn_const.mul hlog.cexp).cexp

private theorem leafPartialSum_posPart {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    (S : LeafSeries C p l sign) (w_log : (C.logarithm sign p p).Representative)
    {c : ℝ} (hc : 0 < c) (y : ComplexSpace (n + k)) :
    leafPartialSum S w_log c y =
      (S.coef 0).ord.value (ordinaryProjection y) + leafPartialSum S.posPart w_log c y := by
  classical
  unfold leafPartialSum
  by_cases h0 : (0 : ℝ) ∈ S.support
  · have h0_mem : (0 : ℝ) ∈ S.terms c := (S.mem_terms c 0).mpr ⟨h0, hc⟩
    have h_erase : S.posPart.terms c = (S.terms c).erase 0 := by
      ext a
      simp only [LeafSeries.mem_terms, Finset.mem_erase, LeafSeries.posPart,
        Set.mem_sdiff, Set.mem_singleton_iff]
      tauto
    rw [← Finset.add_sum_erase _ _ h0_mem, leafWeight_zero, one_mul, h_erase]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    dsimp only [LeafSeries.posPart]
    rw [ite_eq_right ha0]
  · have h0_val : (S.coef 0).ord.value (ordinaryProjection y) = 0 :=
      congrFun (S.absent_ord 0 h0) (ordinaryProjection y)
    have h_eq : S.posPart.terms c = S.terms c := by
      ext a
      simp only [LeafSeries.mem_terms, LeafSeries.posPart, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨ha, _⟩, hc'⟩ => ⟨ha, hc'⟩,
        fun ⟨ha, hc'⟩ => ⟨⟨ha, fun h => h0 (h ▸ ha)⟩, hc'⟩⟩
    rw [h0_val, zero_add, h_eq]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ((S.mem_terms c a).mp ha).1)
    dsimp only [LeafSeries.posPart]
    rw [ite_eq_right ha0]

private theorem leafPartialSum_constant (C : PacketCore Tag F n b) (p l : Fin m) (sign : Bool)
    (z : ℂ) (w_log : (C.logarithm sign p p).Representative)
    {c : ℝ} (hc : 0 < c) (y : ComplexSpace (n + k)) :
    leafPartialSum (LeafSeries.constant C p l sign z) w_log c y = z := by
  classical
  unfold leafPartialSum
  have hterms : (LeafSeries.constant C p l sign z).terms c = {0} := by
    ext a
    simp only [LeafSeries.mem_terms, LeafSeries.constant, Set.mem_singleton_iff,
      Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h ▸ hc⟩⟩
  rw [hterms, Finset.sum_singleton, leafWeight_zero, one_mul]
  dsimp only [LeafSeries.constant]
  rw [ite_eq_left rfl]
  rfl

private theorem leafPartialSum_scale {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    (z : ℂ) (S : LeafSeries C p l sign) (w_log : (C.logarithm sign p p).Representative)
    (c : ℝ) (y : ComplexSpace (n + k)) :
    leafPartialSum (LeafSeries.scale z S) w_log c y = z * leafPartialSum S w_log c y := by
  classical
  unfold leafPartialSum
  have hterms : (LeafSeries.scale z S).terms c = S.terms c := rfl
  rw [hterms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_supp : a ∈ S.support := ((S.mem_terms c a).mp ha).1
  dsimp only [LeafSeries.scale]
  rw [ite_eq_left ha_supp]
  dsimp only [LeafCoef.mul, ordinaryCoefficientMul, LeafCoef.const, ordinaryCoefficientConst]
  ring

private theorem leafPartialSum_mulCoef {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    (X : LeafCoef C p l sign) (S : LeafSeries C p l sign)
    (w_log : (C.logarithm sign p p).Representative) (c : ℝ) (y : ComplexSpace (n + k)) :
    leafPartialSum (LeafSeries.mulCoef X S) w_log c y =
      X.ord.value (ordinaryProjection y) * leafPartialSum S w_log c y := by
  classical
  unfold leafPartialSum
  have hterms : (LeafSeries.mulCoef X S).terms c = S.terms c := rfl
  rw [hterms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_supp : a ∈ S.support := ((S.mem_terms c a).mp ha).1
  dsimp only [LeafSeries.mulCoef]
  rw [ite_eq_left ha_supp]
  dsimp only [LeafCoef.mul, ordinaryCoefficientMul]
  ring

private theorem finset_sum_toList_map {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (f : α → β) : (s.toList.map f).sum = ∑ a ∈ s, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem list_range_sum_eq_finset {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ d ∈ Finset.range n, f d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem leafPartialSum_locSum {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    (s : ℕ → LeafSeries C p l sign) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ d, ∀ a ∈ (s d).support, (d : ℝ) * δ ≤ a)
    (w_log : (C.logarithm sign p p).Representative)
    {c : ℝ} (_hc : 0 < c) (y : ComplexSpace (n + k)) :
    leafPartialSum (LeafSeries.locSum s δ hδ hs) w_log c y =
      ∑ d ∈ Finset.range (⌊c / δ⌋₊ + 1), leafPartialSum (s d) w_log c y := by
  classical
  set L := LeafSeries.locSum s δ hδ hs
  let N := ⌊c / δ⌋₊ + 1
  have hsub : ∀ d ∈ Finset.range N, (s d).terms c ⊆ L.terms c := by
    intro d _ a ha
    obtain ⟨ha_supp, ha_lt⟩ := ((s d).mem_terms c a).mp ha
    exact (L.mem_terms c a).mpr ⟨Set.mem_iUnion.mpr ⟨d, ha_supp⟩, ha_lt⟩
  have hterm_eq : ∀ a ∈ L.terms c,
      leafWeight C sign p w_log a y * (L.coef a).ord.value (ordinaryProjection y) =
        ∑ d ∈ Finset.range N,
          leafWeight C sign p w_log a y * ((s d).coef a).ord.value (ordinaryProjection y) := by
    intro a ha
    obtain ⟨_, ha_lt⟩ := (L.mem_terms c a).mp ha
    have ha_le : ⌊a / δ⌋₊ + 1 ≤ N := by
      dsimp only [N]
      have hdiv : a / δ ≤ c / δ := div_le_div_of_nonneg_right ha_lt.le hδ.le
      exact Nat.add_le_add_right (Nat.floor_le_floor hdiv) 1
    have hcoef : (L.coef a).ord.value (ordinaryProjection y) =
        ∑ d ∈ Finset.range N, ((s d).coef a).ord.value (ordinaryProjection y) := by
      show (LeafCoef.listSum C p l sign
          ((List.range (⌊a / δ⌋₊ + 1)).map fun d => (s d).coef a)).ord.value (ordinaryProjection y) = _
      rw [LeafCoef.listSum_ord_value, List.map_map, Function.comp_def, list_range_sum_eq_finset]
      refine Finset.sum_subset (Finset.range_mono ha_le) ?_
      intro d _ hd_not
      have hd_gt : ⌊a / δ⌋₊ < d := by
        simp only [Finset.mem_range, not_lt] at hd_not
        omega
      have ha_not : a ∉ (s d).support := by
        intro ha_d
        have h1 := hs d a ha_d
        have h2 : (d : ℝ) ≤ a / δ := (le_div_iff₀ hδ).mpr h1
        have h3 : d ≤ ⌊a / δ⌋₊ := Nat.le_floor h2
        omega
      exact congrFun ((s d).absent_ord a ha_not) (ordinaryProjection y)
    rw [hcoef, Finset.mul_sum]
  unfold leafPartialSum
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  symm
  refine Finset.sum_subset (hsub d hd) ?_
  intro a _ ha_not
  have ha_not_supp : a ∉ (s d).support := by
    intro ha_s
    have ha_lt : a < c := ((L.mem_terms c a).mp ‹a ∈ L.terms c›).2
    exact ha_not (((s d).mem_terms c a).mpr ⟨ha_s, ha_lt⟩)
  rw [congrFun ((s d).absent_ord a ha_not_supp) (ordinaryProjection y), mul_zero]

private theorem leafPartialSum_mul_sub {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    (S₁ S₂ : LeafSeries C p l sign) (w_log : (C.logarithm sign p p).Representative)
    (c : ℝ) (y : ComplexSpace (n + k)) :
    leafPartialSum S₁ w_log c y * leafPartialSum S₂ w_log c y -
        leafPartialSum (S₁.mul S₂) w_log c y =
      ∑ q ∈ ((S₁.terms c ×ˢ S₂.terms c).filter fun q => c ≤ q.1 + q.2),
        leafWeight C sign p w_log (q.1 + q.2) y *
          ((S₁.coef q.1).ord.value (ordinaryProjection y) *
            (S₂.coef q.2).ord.value (ordinaryProjection y)) := by
  classical
  let P := S₁.terms c ×ˢ S₂.terms c
  let P_lt := P.filter (fun q => q.1 + q.2 < c)
  let P_ge := P.filter (fun q => c ≤ q.1 + q.2)
  let term (q : ℝ × ℝ) : ℂ :=
    leafWeight C sign p w_log (q.1 + q.2) y *
      ((S₁.coef q.1).ord.value (ordinaryProjection y) *
        (S₂.coef q.2).ord.value (ordinaryProjection y))
  have hprod : leafPartialSum S₁ w_log c y * leafPartialSum S₂ w_log c y = ∑ q ∈ P, term q := by
    unfold leafPartialSum
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [term]
    rw [leafWeight_add]
    ring
  have hsplit : ∑ q ∈ P, term q = (∑ q ∈ P_lt, term q) + (∑ q ∈ P_ge, term q) := by
    have hfilter := Finset.sum_filter_add_sum_filter_not P (fun q : ℝ × ℝ => q.1 + q.2 < c) term
    have hnot : P.filter (fun q : ℝ × ℝ => ¬(q.1 + q.2 < c)) = P_ge := by
      ext q
      simp [P_ge]
    rw [← hnot, hfilter]
  have hlt_eq : ∑ q ∈ P_lt, term q = leafPartialSum (S₁.mul S₂) w_log c y := by
    unfold leafPartialSum
    have hfiber : ∀ a ∈ (S₁.mul S₂).terms c,
        leafWeight C sign p w_log a y *
            ((S₁.mul S₂).coef a).ord.value (ordinaryProjection y) =
          ∑ q ∈ P_lt.filter (fun q => q.1 + q.2 = a), term q := by
      intro a ha
      obtain ⟨_, ha_lt⟩ := ((S₁.mul S₂).mem_terms c a).mp ha
      have hcoef : ((S₁.mul S₂).coef a).ord.value (ordinaryProjection y) =
          ∑ q ∈ (LeafSeries.pairs_finite S₁ S₂ a).toFinset,
            (S₁.coef q.1).ord.value (ordinaryProjection y) *
              (S₂.coef q.2).ord.value (ordinaryProjection y) := by
        show (LeafCoef.listSum C p l sign
          ((LeafSeries.pairs_finite S₁ S₂ a).toFinset.toList.map
            fun q => (S₁.coef q.1).mul (S₂.coef q.2))).ord.value (ordinaryProjection y) = _
        rw [LeafCoef.listSum_ord_value, List.map_map, Function.comp_def, finset_sum_toList_map]
        rfl
      have hfin_eq : (LeafSeries.pairs_finite S₁ S₂ a).toFinset =
          P_lt.filter (fun q => q.1 + q.2 = a) := by
        ext ⟨a₁, a₂⟩
        simp only [Set.Finite.mem_toFinset, LeafSeries.pairs, Set.mem_ofPred_eq, P_lt, P,
          Finset.mem_filter, Finset.mem_product, LeafSeries.mem_terms]
        constructor
        · rintro ⟨h1, h2, hsum⟩
          have h10 := S₁.nonneg a₁ h1
          have h20 := S₂.nonneg a₂ h2
          exact ⟨⟨⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩, by linarith⟩, hsum⟩
        · rintro ⟨⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩, hsum⟩
          exact ⟨h1, h2, hsum⟩
      rw [hcoef, hfin_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqa : q.1 + q.2 = a := (Finset.mem_filter.mp hq).2
      dsimp only [term]
      rw [hqa]
    rw [Finset.sum_congr rfl hfiber]
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ term
    intro q hq
    obtain ⟨hq_mem, hq_lt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_mem
    have h1 := ((S₁.mem_terms c q.1).mp hq1).1
    have h2 := ((S₂.mem_terms c q.2).mp hq2).1
    exact ((S₁.mul S₂).mem_terms c (q.1 + q.2)).mpr ⟨⟨q.1, h1, q.2, h2, rfl⟩, hq_lt⟩
  rw [hprod, hsplit, hlt_eq]
  ring

/-! ## Section 6c: Atom Tracking and SubJetBounds for Leaf Coefficients -/

private def SeriesAtomsIn {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    (S : LeafSeries C p l sign) (P : ℝ) (L : List ℝ) : Prop :=
  ∀ a < P, ∀ b₀ ∈ (S.coef a).atoms, b₀ ∈ L

private theorem seriesAtomsIn_mono_list {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    {S : LeafSeries C p l sign} {P : ℝ} {L₁ L₂ : List ℝ}
    (h : SeriesAtomsIn S P L₁) (hsub : ∀ b₀ ∈ L₁, b₀ ∈ L₂) :
    SeriesAtomsIn S P L₂ :=
  fun a ha b₀ hb₀ => hsub b₀ (h a ha b₀ hb₀)

private theorem seriesAtomsIn_lastBackgroundSeries (C : PacketCore Tag F n b) (p l : Fin m)
    (sign : Bool) (P : ℝ) :
    SeriesAtomsIn (lastBackgroundSeries C p l sign) P (lastExpCutoffAtoms C p l sign P) := by
  intro a ha b₀ hb₀
  dsimp only [lastBackgroundSeries] at hb₀
  split_ifs at hb₀ with ha_mem
  · simp only [LeafCoef.background, List.mem_singleton] at hb₀
    subst hb₀
    unfold lastExpCutoffAtoms
    refine List.mem_cons_of_mem 0 (List.mem_append_left _ ?_)
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    exact ⟨ha_mem, ha.le⟩
  · simp [LeafCoef.zero] at hb₀

private theorem seriesAtomsIn_posPart {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    {S : LeafSeries C p l sign} {P : ℝ} {L : List ℝ} (h : SeriesAtomsIn S P L) :
    SeriesAtomsIn S.posPart P L := by
  intro a ha b₀ hb₀
  dsimp only [LeafSeries.posPart] at hb₀
  split_ifs at hb₀ with ha0
  · simp [LeafCoef.zero] at hb₀
  · exact h a ha b₀ hb₀

private theorem seriesAtomsIn_constant (C : PacketCore Tag F n b) (p l : Fin m) (sign : Bool)
    (z : ℂ) (P : ℝ) (L : List ℝ) :
    SeriesAtomsIn (LeafSeries.constant C p l sign z) P L := by
  intro a _ b₀ hb₀
  dsimp only [LeafSeries.constant] at hb₀
  split_ifs at hb₀ <;> simp [LeafCoef.const, LeafCoef.zero] at hb₀

private theorem seriesAtomsIn_scale {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    (z : ℂ) {S : LeafSeries C p l sign} {P : ℝ} {L : List ℝ} (h : SeriesAtomsIn S P L) :
    SeriesAtomsIn (LeafSeries.scale z S) P L := by
  intro a ha b₀ hb₀
  dsimp only [LeafSeries.scale] at hb₀
  split_ifs at hb₀ with ha_supp
  · simp only [LeafCoef.mul, LeafCoef.const, List.nil_append] at hb₀
    exact h a ha b₀ hb₀
  · simp [LeafCoef.zero] at hb₀

private theorem seriesAtomsIn_mulCoef {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    {X : LeafCoef C p l sign} {S : LeafSeries C p l sign} {P : ℝ} {L : List ℝ}
    (hX : ∀ b₀ ∈ X.atoms, b₀ ∈ L) (hS : SeriesAtomsIn S P L) :
    SeriesAtomsIn (LeafSeries.mulCoef X S) P L := by
  intro a ha b₀ hb₀
  dsimp only [LeafSeries.mulCoef] at hb₀
  split_ifs at hb₀ with ha_supp
  · simp only [LeafCoef.mul, List.mem_append] at hb₀
    rcases hb₀ with hb₀ | hb₀
    · exact hX b₀ hb₀
    · exact hS a ha b₀ hb₀
  · simp [LeafCoef.zero] at hb₀

private theorem seriesAtomsIn_mul {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    {S₁ S₂ : LeafSeries C p l sign} {P : ℝ} {L : List ℝ}
    (h₁ : SeriesAtomsIn S₁ P L) (h₂ : SeriesAtomsIn S₂ P L) :
    SeriesAtomsIn (S₁.mul S₂) P L := by
  intro a ha b₀ hb₀
  obtain ⟨Y, hY, hbY⟩ := LeafCoef.listSum_atoms _ hb₀
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hY
  have hqp : q ∈ LeafSeries.pairs S₁ S₂ a :=
    (LeafSeries.pairs_finite S₁ S₂ a).mem_toFinset.mp (Finset.mem_toList.mp hq)
  have hq1_nn := S₁.nonneg q.1 hqp.1
  have hq2_nn := S₂.nonneg q.2 hqp.2.1
  have hsum := hqp.2.2
  simp only [LeafCoef.mul, List.mem_append] at hbY
  rcases hbY with hbY | hbY
  · exact h₁ q.1 (by linarith) b₀ hbY
  · exact h₂ q.2 (by linarith) b₀ hbY

private theorem seriesAtomsIn_pow {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    {S : LeafSeries C p l sign} {P : ℝ} {L : List ℝ} (h : SeriesAtomsIn S P L) (d : ℕ) :
    SeriesAtomsIn (S.pow d) P L := by
  induction d with
  | zero => exact seriesAtomsIn_constant C p l sign 1 P L
  | succ d ih => exact seriesAtomsIn_mul ih h

private theorem seriesAtomsIn_locSum {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    (s : ℕ → LeafSeries C p l sign) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ d, ∀ a ∈ (s d).support, (d : ℝ) * δ ≤ a)
    {P : ℝ} {L : List ℝ} (h : ∀ d, SeriesAtomsIn (s d) P L) :
    SeriesAtomsIn (LeafSeries.locSum s δ hδ hs) P L := by
  intro a ha b₀ hb₀
  obtain ⟨Y, hY, hbY⟩ := LeafCoef.listSum_atoms _ hb₀
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hY
  exact h d a ha b₀ hbY

private theorem seriesAtomsIn_exp {C : PacketCore Tag F n b} {p l : Fin m} {sign : Bool}
    {S : LeafSeries C p l sign} (hS : S.Positive) {P : ℝ} {L : List ℝ}
    (h : SeriesAtomsIn S P L) :
    SeriesAtomsIn (S.exp hS) P L :=
  seriesAtomsIn_locSum _ _ _ _ fun d => seriesAtomsIn_scale _ (seriesAtomsIn_pow h d)

private theorem cutoffAtoms_mem_lastExpAtoms (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (sign : Bool) {b₀ : ℝ} (hb₀ : b₀ ∈ lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)) :
    (sign, b₀) ∈ lastExpAtoms C p l R := by
  unfold lastExpAtoms
  refine List.mem_append_right _ ?_
  rw [List.mem_flatMap]
  refine ⟨t, List.mem_append_left _ ht, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨sign, by cases sign <;> simp, List.mem_map.mpr ⟨b₀, hb₀, rfl⟩⟩

private theorem leafCoef_subJetBound_of_cutoffAtoms (C : PacketCore Tag F n b) (p l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (sign : Bool)
    (X : LeafCoef C p l sign)
    (hX : ∀ b₀ ∈ X.atoms, b₀ ∈ lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (i : ι) (j : Fin m) (sign' : Bool) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign' j).domain →
        ∀ word ∈ R.derivatives,
          SubJetBound (fun y : ComplexSpace (n + k) => X.ord.value (ordinaryProjection y))
            ((A.test i).input z) word M := by
  have hclosed3 : Metric.closedBall (germPoint b) (3 * lastExpRadius C p l R) ⊆ X.ord.domain :=
    closedBall_subset_ord_domain_of_atoms C p l sign X
      (fun b₀ hb₀ => lastExpRadius_le_of_mem C p l R
        (cutoffAtoms_mem_lastExpAtoms C p l R t ht sign (hX b₀ hb₀)))
  let K := Metric.closedBall (germPoint b) (2 * lastExpRadius C p l R)
  have hK : IsCompact K := isCompact_closedBall (germPoint b) (2 * lastExpRadius C p l R)
  have hKA : K ⊆ X.ord.domain := by
    intro y hy
    apply hclosed3
    rw [Metric.mem_closedBall] at hy ⊢
    have hpos := lastExpRadius_pos C p l R
    linarith
  let allSubwords := R.derivatives.toList.flatMap List.sublists
  have hall : ∀ u ∈ allSubwords, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ K →
        ‖complexIndependentJet u (fun y => X.ord.value (ordinaryProjection y)) x‖ ≤ M := by
    intro u _
    obtain ⟨M0, hM0⟩ := ordinaryCoefficient_jet_bounded_local X.ord hK hKA u
    exact ⟨max 0 M0, le_max_left 0 M0, fun x hx => (hM0 x hx).trans (le_max_right 0 M0)⟩
  obtain ⟨M1, _, hM1⟩ := exists_uniform_bound_of_list allSubwords
    (fun u M => ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ K →
      ‖complexIndependentJet u (fun y => X.ord.value (ordinaryProjection y)) x‖ ≤ M)
    (fun u m1 m2 hm h x hx => (h x hx).trans hm) hall
  refine ⟨max 1 M1, le_max_left 1 M1, ?_⟩
  intro i j sign' z hz_room word hword u hu
  have hu_mem : u ∈ allSubwords := by
    dsimp only [allSubwords]
    rw [List.mem_flatMap]
    exact ⟨word, Finset.mem_toList.mpr hword, List.mem_sublists.mpr hu⟩
  have h_ord := ((A.test i).room_ordinary_range hz_room).2
  have h_ball : (A.test i).ordinary.value z ∈
      Metric.ball (germPoint b) (2 * lastExpRadius C p l R) :=
    (hW.2.2.2.2.2.2.2.2.2.2.2.2.1 h_ord).2
  have h_proj_K : ordinaryProjection ((A.test i).input z) ∈ K := by
    rw [ordinaryProjection_input]
    exact Metric.ball_subset_closedBall h_ball
  exact (hM1 u hu_mem ((A.test i).input z) h_proj_K).trans (le_max_right 1 M1)

private theorem leafCoef_smooth_on_preimage_ball (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (sign : Bool) (X : LeafCoef C p l sign)
    (hX : ∀ b₀ ∈ X.atoms, b₀ ∈ lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ComplexSpace (n + k) => X.ord.value (ordinaryProjection y))
      (ordinaryProjection (k := k) ⁻¹' Metric.ball (germPoint b) (2 * lastExpRadius C p l R)) := by
  have hclosed3 : Metric.closedBall (germPoint b) (3 * lastExpRadius C p l R) ⊆ X.ord.domain :=
    closedBall_subset_ord_domain_of_atoms C p l sign X
      (fun b₀ hb₀ => lastExpRadius_le_of_mem C p l R
        (cutoffAtoms_mem_lastExpAtoms C p l R t ht sign (hX b₀ hb₀)))
  have hsub : ordinaryProjection (k := k) ⁻¹' Metric.ball (germPoint b) (2 * lastExpRadius C p l R) ⊆
      ordinaryProjection (k := k) ⁻¹' X.ord.domain := by
    intro y hy
    apply hclosed3
    have hy' : ordinaryProjection y ∈ Metric.closedBall (germPoint b) (2 * lastExpRadius C p l R) :=
      Metric.ball_subset_closedBall hy
    rw [Metric.mem_closedBall] at hy' ⊢
    have hpos := lastExpRadius_pos C p l R
    linarith
  exact (((X.ord.analytic.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).comp
    contDiff_ordinaryProjection.contDiffOn (fun _ hx => hx)).mono hsub

private theorem subJetBound_exp_sub_one_two_bounds {d : ℕ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) {f : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)}
    {M_small M_const : ℝ} (hMs : 0 ≤ M_small) (hMc : 1 ≤ M_const)
    (bfs : SubJetBound f x w M_small) (bfc : SubJetBound f x w M_const) :
    SubJetBound (fun y => Complex.exp (f y) - 1) x w
      (((2 : ℝ) ^ w.length * (w.length.factorial : ℝ) *
        M_const ^ w.length * Real.exp M_const) * M_small) := by
  intro u hu
  have h1pow2 : (1 : ℝ) ≤ (2 : ℝ) ^ w.length := one_le_pow₀ (by norm_num)
  have h1fact : (1 : ℝ) ≤ (w.length.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero w.length)
  have h1Mc : (1 : ℝ) ≤ M_const ^ w.length := one_le_pow₀ hMc
  have h1pref : (1 : ℝ) ≤ (2 : ℝ) ^ w.length * (w.length.factorial : ℝ) * M_const ^ w.length := by
    nlinarith [mul_le_mul h1pow2 h1fact zero_le_one (by positivity)]
  cases u using List.reverseRecOn with
  | nil =>
    change ‖Complex.exp (f x) - 1‖ ≤ _
    have h1 : Complex.exp (f x) - 1 = Complex.exp (f x) - exponentialTaylor 1 (f x) := by
      simp [exponentialTaylor]
    rw [h1]
    have hrem := exponentialTaylor_remainder 1 (f x)
    simp only [pow_one] at hrem
    have hfx_s : ‖f x‖ ≤ M_small := bfs.value_le
    have hfx_c : ‖f x‖ ≤ M_const := bfc.value_le
    have hexp_c : Real.exp ‖f x‖ ≤ Real.exp M_const := Real.exp_le_exp.mpr hfx_c
    have hmul1 : ‖f x‖ * Real.exp ‖f x‖ ≤ M_small * Real.exp M_const :=
      mul_le_mul hfx_s hexp_c (Real.exp_nonneg _) hMs
    have hmul2 : M_small * Real.exp M_const ≤
        ((2 : ℝ) ^ w.length * (w.length.factorial : ℝ) *
          M_const ^ w.length * Real.exp M_const) * M_small := by
      calc
        M_small * Real.exp M_const = 1 * Real.exp M_const * M_small := by ring
        _ ≤ ((2 : ℝ) ^ w.length * (w.length.factorial : ℝ) *
            M_const ^ w.length * Real.exp M_const) * M_small :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1pref (Real.exp_nonneg M_const)) hMs
    exact hrem.trans (hmul1.trans hmul2)
  | append_singleton u' s =>
    have hu'w : u'.Sublist w := (List.sublist_append_left u' [s]).trans hu
    have happ := congrFun (independentJet_append u' [s] (fun y => Complex.exp (f y) - 1)) x
    rw [← happ]
    have hcongr : (fun y => complexIndependentJet [s] (fun z => Complex.exp (f z) - 1) y) =ᶠ[nhds x]
        (fun y => Complex.exp (f y) * complexIndependentJet [s] f y) := by
      refine Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => ?_
      have hslot := independentJet_exp_sub_taylor_slot hU hf 1 s hy
      have ht1 : exponentialTaylor 1 = fun _ => 1 := by funext z; simp [exponentialTaylor]
      have ht0 : exponentialTaylor 0 = fun _ => 0 := by funext z; simp [exponentialTaylor]
      simp only [Nat.sub_self, ht1, ht0, sub_zero] at hslot
      exact hslot
    rw [independentJet_congr_nhds u' hcongr]
    have bexp : SubJetBound (fun y => Complex.exp (f y)) x u'
        ((w.length.factorial : ℝ) * M_const ^ w.length * Real.exp M_const) := by
      have b0 := subJetBound_exp hU hf hx hu'w.length_le hMc (bfc.sublist hu'w)
      have hexp_le : ‖Complex.exp (f x)‖ ≤ Real.exp M_const := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm (f x)).trans bfc.value_le)
      exact b0.mono (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have bslot : SubJetBound (fun y => complexIndependentJet [s] f y) x u' M_small := by
      intro v hv
      have hv_app := congrFun (independentJet_append v [s] f) x
      change ‖complexIndependentJet v (complexIndependentJet [s] f) x‖ ≤ M_small
      rw [hv_app]
      exact bfs (v ++ [s]) ((List.Sublist.append hv (List.Sublist.refl [s])).trans hu)
    have bprod := subJetBound_mul hU hf.cexp (independentJet_smooth hU hf [s]) hx bexp bslot
    have h_u' := bprod u' (List.Sublist.refl u')
    have h2pow : (2 : ℝ) ^ u'.length ≤ (2 : ℝ) ^ w.length :=
      pow_le_pow_right₀ (by norm_num) hu'w.length_le
    have hnonneg : 0 ≤ ((w.length.factorial : ℝ) * M_const ^ w.length * Real.exp M_const) * M_small :=
      mul_nonneg (by positivity) hMs
    calc
      ‖complexIndependentJet u' (fun y => Complex.exp (f y) * complexIndependentJet [s] f y) x‖ ≤
        (2 : ℝ) ^ u'.length *
          ((w.length.factorial : ℝ) * M_const ^ w.length * Real.exp M_const) * M_small := h_u'
      _ = (2 : ℝ) ^ u'.length *
          (((w.length.factorial : ℝ) * M_const ^ w.length * Real.exp M_const) * M_small) := by ring
      _ ≤ (2 : ℝ) ^ w.length *
          (((w.length.factorial : ℝ) * M_const ^ w.length * Real.exp M_const) * M_small) :=
        mul_le_mul_of_nonneg_right h2pow hnonneg
      _ = ((2 : ℝ) ^ w.length * (w.length.factorial : ℝ) *
          M_const ^ w.length * Real.exp M_const) * M_small := by ring

/-! ## Section 6d: Last-Band Scale and Leaf-Weight SubJetBounds -/

private theorem independentJet_singleton_coord {d : ℕ} (idx : Fin d)
    (s : ComplexDerivativeSlot d) :
    complexIndependentJet [s] (fun y : ComplexSpace d => y idx) =
      fun _ => (Pi.single s.1 (if s.2 then Complex.I else (1 : ℂ)) : ComplexSpace d) idx := by
  funext y
  obtain ⟨j, imag⟩ := s
  let L : ComplexSpace d →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) idx
  have h1 : HasFDerivAt (fun z : ComplexSpace d => z idx) L y := L.hasFDerivAt
  change fderiv ℝ (fun z : ComplexSpace d => z idx) y _ = _
  rw [h1.fderiv]
  rfl

private theorem norm_independentJet_coord_le_one {d : ℕ} (idx : Fin d)
    (u : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) (hu : u ≠ []) :
    ‖complexIndependentJet u (fun y : ComplexSpace d => y idx) x‖ ≤ 1 := by
  cases u using List.reverseRecOn with
  | nil => exact absurd rfl hu
  | append_singleton u' s =>
    have happ := congrFun (independentJet_append u' [s] (fun y : ComplexSpace d => y idx)) x
    rw [← happ, independentJet_singleton_coord idx s]
    set c : ℂ := (Pi.single s.1 (if s.2 then Complex.I else (1 : ℂ)) : ComplexSpace d) idx
    have hc : ‖c‖ ≤ 1 := by
      dsimp only [c]
      rw [Pi.single_apply]
      split_ifs <;> simp
    exact (subJetBound_const c x u' u' (List.Sublist.refl u')).trans hc

private theorem lastBand_dependent_scaleValue_eq (C : PacketCore Tag F n b)
    (p : Fin m) (hlast : p.val + 1 = m) (sign : Bool)
    (room : Hilbert16.PacketCalculus.CurrentRoom C sign p)
    (hp_dep : p ∉ Set.range F.freeNode) {y : ComplexSpace (n + k)} (hy : y ∈ room.domain) :
    room.scaleValue p y =
      Complex.exp ((C.background sign p p).value (room.background p) y) := by
  unfold Hilbert16.PacketCalculus.CurrentRoom.scaleValue
  congr 1
  have hflag := (room.flag_equations y hy).2 p hp_dep
  have hsum : (∑ j : Fin m, (F.coefficient p j : ℂ) *
      Complex.exp ((C.logarithm sign p j).value (room.logarithm j) y)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hjp : j ≤ p := Fin.le_def.mpr (by have := j.isLt; omega)
    rw [F.triangular p j hjp, Complex.ofReal_zero, zero_mul]
  rw [hflag, hsum, zero_add]

private theorem backgroundRep_subJetBound (C : PacketCore Tag F n b) (p l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (i : ι) (sign : Bool) (l' : Fin m) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign p).belowSide)
    (hready : B.threshold.Ready (A.test i).path z.re)
    (w_bg : (C.background sign p l').Representative)
    (hx_bg : (A.test i).input z ∈ (C.background sign p l').domain w_bg)
    (htag_bg : (C.background sign p l').tag w_bg = (E i).lift sign p)
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ R.derivatives) :
    SubJetBound ((C.background sign p l').value w_bg) ((A.test i).input z) word
      (max 1 B.background_jets.choose) := by
  intro u hu
  have hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
    BandRoom.belowSide_subset_domain _ hz
  have heq := Hilbert16.PacketCalculus.evaluation_jet_at_representative
    ((E i).background sign p l') hz_dom
    ⟨w_bg, hx_bg, htag_bg.trans ((E i).background_lift sign p l').symm⟩ u
  dsimp only at heq
  rw [← heq]
  have hu_W : u ∈ W.derivatives := hW.2.2.1 (R.derivatives_sublist word hword u hu)
  exact (B.background_jets.choose_spec i sign p l' u hu_W z hz hready).trans
    (le_max_right 1 _)

private theorem lastBand_scaleValue_jet_ne_nil (C : PacketCore Tag F n b)
    (p : Fin m) (hlast : p.val + 1 = m) (l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (i : ι) (sign : Bool) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign p).belowSide)
    (hready : B.threshold.Ready (A.test i).path z.re)
    (room : Hilbert16.PacketCalculus.CurrentRoom C sign p)
    (hroom_lift : room.lift = (E i).lift sign p)
    (hx : (A.test i).input z ∈ room.domain)
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ R.derivatives)
    {u : List (ComplexDerivativeSlot (n + k))} (hu : u.Sublist word) (hne : u ≠ []) :
    ‖complexIndependentJet u (room.scaleValue p) ((A.test i).input z)‖ ≤
      ((wordBound R).factorial : ℝ) * (max 1 B.background_jets.choose) ^ (wordBound R) *
        Real.exp (expBgRoomBound W A) := by
  let N := wordBound R
  set K_scale : ℝ := (N.factorial : ℝ) * (max 1 B.background_jets.choose) ^ N *
    Real.exp (expBgRoomBound W A)
  have h1fact : (1 : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have h1pow : (1 : ℝ) ≤ (max 1 B.background_jets.choose) ^ N :=
    one_le_pow₀ (le_max_left 1 _)
  have h1exp : (1 : ℝ) ≤ Real.exp (expBgRoomBound W A) :=
    Real.one_le_exp (expBgRoomBound_nonneg W A)
  have h1K : (1 : ℝ) ≤ K_scale := by
    dsimp only [K_scale]
    have h12 : (1 : ℝ) ≤ (N.factorial : ℝ) * (max 1 B.background_jets.choose) ^ N := by
      nlinarith
    nlinarith
  by_cases hp_free : p ∈ Set.range F.freeNode
  · obtain ⟨l₀, hl₀⟩ := hp_free
    have hgerm := room.free_scale_germ l₀ ((A.test i).input z) hx
    rw [hl₀] at hgerm
    rw [independentJet_congr_nhds u hgerm]
    exact (norm_independentJet_coord_le_one (Fin.natAdd n l₀) u ((A.test i).input z) hne).trans h1K
  · have hcongr : room.scaleValue p =ᶠ[nhds ((A.test i).input z)]
        fun y => Complex.exp ((C.background sign p p).value (room.background p) y) :=
      Filter.eventuallyEq_of_mem (room.domain_open.mem_nhds hx)
        (fun y hy => lastBand_dependent_scaleValue_eq C p hlast sign room hp_free hy)
    rw [independentJet_congr_nhds u hcongr]
    have hx_bg : (A.test i).input z ∈ (C.background sign p p).domain (room.background p) :=
      ((room.mem_domain _).mp hx).2 p
    have htag_bg : (C.background sign p p).tag (room.background p) = (E i).lift sign p :=
      (room.background_lift p).trans hroom_lift
    have b_bg := backgroundRep_subJetBound C p l hW A E B i sign p hz hready
      (room.background p) hx_bg htag_bg hword
    have bexp := subJetBound_exp ((C.background sign p p).domain_open (room.background p))
      ((C.background sign p p).smooth (room.background p)) hx_bg
      (length_le_wordBound (R := R) hword) (le_max_left 1 _) b_bg
    have hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
      BandRoom.belowSide_subset_domain _ hz
    have hval_eq : (C.background sign p p).value (room.background p) ((A.test i).input z) =
        ((A.test i).geometry.determination sign p).background z p :=
      (Hilbert16.PacketCalculus.evaluation_jet_at_representative
        ((E i).background sign p p) hz_dom
        ⟨room.background p, hx_bg, htag_bg.trans ((E i).background_lift sign p p).symm⟩ []).symm.trans
        ((E i).background_identity sign p p z hz_dom)
    have hval_le : ‖(C.background sign p p).value (room.background p) ((A.test i).input z)‖ ≤
        expBgRoomBound W A := by
      rw [hval_eq]
      exact norm_band_background_le_room A i sign p p hz_dom
    have hexp_le : ‖Complex.exp ((C.background sign p p).value (room.background p)
        ((A.test i).input z))‖ ≤ Real.exp (expBgRoomBound W A) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hval_le)
    exact (bexp u hu).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

private theorem leafWeight_subJetBound (C : PacketCore Tag F n b)
    (p : Fin m) (hlast : p.val + 1 = m) (l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (sign : Bool) (a : ℝ) :
    ∃ M_W : ℝ, 1 ≤ M_W ∧
      ∀ (i : ι) (z : ℂ) (w_log : (C.logarithm sign p p).Representative)
        (word : List (ComplexDerivativeSlot (n + k))),
        z ∈ ((A.test i).geometry.room sign p).belowSide →
        B.threshold.Ready (A.test i).path z.re →
        (A.test i).input z ∈ (C.logarithm sign p p).domain w_log →
        (C.logarithm sign p p).tag w_log = (E i).lift sign p →
        word ∈ R.derivatives →
        SubJetBound (leafWeight C sign p w_log a) ((A.test i).input z) word
          (M_W * Real.exp (-a * (((A.test i).geometry.determination sign p).scale p z).re)) := by
  let N := wordBound R
  let K_scale : ℝ := (N.factorial : ℝ) * (max 1 B.background_jets.choose) ^ N *
    Real.exp (expBgRoomBound W A)
  have h1fact : (1 : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have h1pow : (1 : ℝ) ≤ (max 1 B.background_jets.choose) ^ N :=
    one_le_pow₀ (le_max_left 1 _)
  have h1exp : (1 : ℝ) ≤ Real.exp (expBgRoomBound W A) :=
    Real.one_le_exp (expBgRoomBound_nonneg W A)
  have h1K : (1 : ℝ) ≤ K_scale := by
    dsimp only [K_scale]
    have h12 : (1 : ℝ) ≤ (N.factorial : ℝ) * (max 1 B.background_jets.choose) ^ N := by
      nlinarith
    nlinarith
  let A_coef : ℝ := max 1 |a| * K_scale
  have h1A : 1 ≤ A_coef := by
    dsimp only [A_coef]
    have : (1 : ℝ) ≤ max 1 |a| := le_max_left 1 |a|
    nlinarith
  let M_W : ℝ := (N.factorial : ℝ) * A_coef ^ N
  have h1MW : 1 ≤ M_W := by
    dsimp only [M_W]
    have : (1 : ℝ) ≤ A_coef ^ N := one_le_pow₀ h1A
    nlinarith
  refine ⟨M_W, h1MW, ?_⟩
  intro i z w_log word hz hready hx_log htag_log hword
  have hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
    BandRoom.belowSide_subset_domain _ hz
  obtain ⟨W_z, room, _, hzW_z, hroom_lift, hroom_dom⟩ :=
    Hilbert16.PacketCalculus.bandMonomial_local_coverage (E i) sign p 0 z hz_dom
  have hx_room : (A.test i).input z ∈ room.domain := hroom_dom z ⟨hzW_z, hz_dom⟩
  have hcongr : leafWeight C sign p w_log a =ᶠ[nhds ((A.test i).input z)]
      fun y => Complex.exp (-(a : ℂ) * room.scaleValue p y) := by
    have hopen : IsOpen ((C.logarithm sign p p).domain w_log ∩ room.domain) :=
      ((C.logarithm sign p p).domain_open w_log).inter room.domain_open
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hx_log, hx_room⟩) fun y hy => ?_
    unfold leafWeight Hilbert16.PacketCalculus.CurrentRoom.scaleValue
    have htag_eq : (C.logarithm sign p p).tag w_log =
        (C.logarithm sign p p).tag (room.logarithm p) :=
      htag_log.trans (hroom_lift.symm.trans (room.logarithm_lift p).symm)
    have hov := (C.logarithm sign p p).overlap w_log (room.logarithm p) htag_eq
      ⟨hy.1, ((room.mem_domain y).mp hy.2).1 p⟩
    rw [hov]
  refine SubJetBound.congr_nhds hcongr.symm ?_
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => -(a : ℂ) * room.scaleValue p y) room.domain :=
    contDiffOn_const.mul (room.scale_smooth p)
  have bF_ne : ∀ u, u.Sublist word → u ≠ [] →
      ‖complexIndependentJet u (fun y => -(a : ℂ) * room.scaleValue p y)
        ((A.test i).input z)‖ ≤ A_coef := by
    intro u hu hne
    rw [independentJet_const_mul room.domain_open (-(a : ℂ)) (room.scale_smooth p) u hx_room,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hscale := lastBand_scaleValue_jet_ne_nil C p hlast l hW A E B i sign hz hready
      room hroom_lift hx_room hword hu hne
    exact mul_le_mul (le_max_right 1 |a|) hscale (norm_nonneg _) (by positivity)
  have bexp := subJetBound_exp_ne_nil room.domain_open hF_smooth hx_room
    (length_le_wordBound (R := R) hword) h1A bF_ne
  have hlog_val : (C.logarithm sign p p).value (room.logarithm p) ((A.test i).input z) =
      ((A.test i).geometry.determination sign p).logarithm p z :=
    (Hilbert16.PacketCalculus.evaluation_jet_at_representative
      ((E i).logarithm sign p p) hz_dom
      ⟨room.logarithm p, ((room.mem_domain _).mp hx_room).1 p,
        (room.logarithm_lift p).trans (hroom_lift.trans ((E i).logarithm_lift sign p p).symm)⟩
      []).symm.trans
      ((E i).logarithm_identity sign p p z hz_dom)
  have hscale_val : room.scaleValue p ((A.test i).input z) =
      ((A.test i).geometry.determination sign p).scale p z := by
    unfold Hilbert16.PacketCalculus.CurrentRoom.scaleValue BandDetermination.scale
    rw [hlog_val]
  have hnorm_exp : ‖Complex.exp (-(a : ℂ) * room.scaleValue p ((A.test i).input z))‖ =
      Real.exp (-a * (((A.test i).geometry.determination sign p).scale p z).re) := by
    rw [hscale_val, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, neg_mul]
  rw [hnorm_exp] at bexp
  exact bexp

/-! ## Section 6e: Partial Sum, Power, Exponential, and Background Transition Bounds -/

private def ordBallPreimage (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) : Set (ComplexSpace (n + k)) :=
  ordinaryProjection (k := k) ⁻¹' Metric.ball (germPoint b) (2 * lastExpRadius C p l R)

private theorem isOpen_ordBallPreimage (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) :
    IsOpen (ordBallPreimage C p l R) :=
  Metric.isOpen_ball.preimage continuous_ordinaryProjection

private theorem input_mem_ordBallPreimage (C : PacketCore Tag F n b) (p l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (i : ι) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
    (A.test i).input z ∈ ordBallPreimage C p l R := by
  change ordinaryProjection ((A.test i).input z) ∈
    Metric.ball (germPoint b) (2 * lastExpRadius C p l R)
  rw [ordinaryProjection_input]
  exact (hW.2.2.2.2.2.2.2.2.2.2.2.2.1 (((A.test i).room_ordinary_range hz).2)).2

private theorem leafPartialSum_smooth (C : PacketCore Tag F n b) (p l : Fin m)
    (R : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (sign : Bool) (S : LeafSeries C p l sign)
    (hS_atoms : SeriesAtomsIn S (max 0 t.budget + 1)
      (lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)))
    {c' : ℝ} (hc' : c' ≤ max 0 t.budget + 1)
    (w_log : (C.logarithm sign p p).Representative) :
    ContDiffOn ℝ (⊤ : ℕ∞) (leafPartialSum S w_log c')
      (ordBallPreimage C p l R ∩ (C.logarithm sign p p).domain w_log) := by
  unfold leafPartialSum
  refine ContDiffOn.sum fun a ha => ?_
  have ha_lt : a < max 0 t.budget + 1 := lt_of_lt_of_le ((S.mem_terms c' a).mp ha).2 hc'
  have h_w : ContDiffOn ℝ (⊤ : ℕ∞) (leafWeight C sign p w_log a)
      (ordBallPreimage C p l R ∩ (C.logarithm sign p p).domain w_log) :=
    leafWeight_smooth C sign p w_log a Set.inter_subset_right
  have h_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (S.coef a).ord.value (ordinaryProjection y))
      (ordBallPreimage C p l R ∩ (C.logarithm sign p p).domain w_log) :=
    (leafCoef_smooth_on_preimage_ball C p l R t ht sign (S.coef a)
      (hS_atoms a ha_lt)).mono Set.inter_subset_left
  exact h_w.mul h_c

private theorem leafTerm_subJetBound (C : PacketCore Tag F n b)
    (p : Fin m) (hlast : p.val + 1 = m) (l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (sign : Bool)
    {a δ : ℝ} (hδa : δ ≤ a) (X : LeafCoef C p l sign)
    (hX : ∀ b₀ ∈ X.atoms, b₀ ∈ lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (i : ι) (z : ℂ) (w_log : (C.logarithm sign p p).Representative)
        (word : List (ComplexDerivativeSlot (n + k))),
        z ∈ ((A.test i).geometry.room sign p).belowSide →
        B.threshold.Ready (A.test i).path z.re →
        0 ≤ (((A.test i).geometry.determination sign p).scale p z).re →
        (A.test i).input z ∈ (C.logarithm sign p p).domain w_log →
        (C.logarithm sign p p).tag w_log = (E i).lift sign p →
        word ∈ R.derivatives →
        SubJetBound (fun y => leafWeight C sign p w_log a y * X.ord.value (ordinaryProjection y))
          ((A.test i).input z) word
          (K * Real.exp (-δ * (((A.test i).geometry.determination sign p).scale p z).re)) := by
  obtain ⟨M_W, h1MW, hMW⟩ := leafWeight_subJetBound C p hlast l hW A E B sign a
  obtain ⟨M_X, h1MX, hMX⟩ := leafCoef_subJetBound_of_cutoffAtoms C p l hW A t ht sign X hX
  let K : ℝ := (2 : ℝ) ^ (wordBound R) * M_W * M_X
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, ?_⟩
  intro i z w_log word hz hready hY0 hx_log htag_log hword
  have hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
    BandRoom.belowSide_subset_domain _ hz
  let U := ordBallPreimage C p l R ∩ (C.logarithm sign p p).domain w_log
  have hU_open : IsOpen U :=
    (isOpen_ordBallPreimage C p l R).inter ((C.logarithm sign p p).domain_open w_log)
  have hx_U : (A.test i).input z ∈ U :=
    ⟨input_mem_ordBallPreimage C p l hW A i sign p hz_dom, hx_log⟩
  have h_w_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (leafWeight C sign p w_log a) U :=
    leafWeight_smooth C sign p w_log a Set.inter_subset_right
  have h_c_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => X.ord.value (ordinaryProjection y)) U :=
    (leafCoef_smooth_on_preimage_ball C p l R t ht sign X hX).mono Set.inter_subset_left
  have bW := hMW i z w_log word hz hready hx_log htag_log hword
  have bX := hMX i p sign z hz_dom word hword
  have bmul := subJetBound_mul hU_open h_w_smooth h_c_smooth hx_U bW bX
  set Y := (((A.test i).geometry.determination sign p).scale p z).re
  have h2pow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ (wordBound R) :=
    pow_le_pow_right₀ (by norm_num) (length_le_wordBound (R := R) hword)
  have hexp_le : Real.exp (-a * Y) ≤ Real.exp (-δ * Y) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  refine bmul.mono ?_
  calc
    (2 : ℝ) ^ word.length * (M_W * Real.exp (-a * Y)) * M_X =
        ((2 : ℝ) ^ word.length * M_W * M_X) * Real.exp (-a * Y) := by ring
    _ ≤ ((2 : ℝ) ^ (wordBound R) * M_W * M_X) * Real.exp (-δ * Y) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2pow (by linarith)) (by linarith)
      · exact hexp_le
      · exact Real.exp_nonneg _
      · exact hK0

private theorem exists_subJetBound_finset_sum {α : Type*} [DecidableEq α]
    (C : PacketCore Tag F n b) (p l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (sign : Bool) (γ : ℝ) (s : Finset α)
    (term : α → (C.logarithm sign p p).Representative → ComplexSpace (n + k) → ℂ)
    (hterm_smooth : ∀ q ∈ s, ∀ w_log,
      ContDiffOn ℝ (⊤ : ℕ∞) (term q w_log)
        (ordBallPreimage C p l R ∩ (C.logarithm sign p p).domain w_log))
    (hterm_bound : ∀ q ∈ s, ∃ K_q : ℝ, 0 ≤ K_q ∧
      ∀ (i : ι) (z : ℂ) (w_log : (C.logarithm sign p p).Representative)
        (word : List (ComplexDerivativeSlot (n + k))),
        z ∈ ((A.test i).geometry.room sign p).belowSide →
        B.threshold.Ready (A.test i).path z.re →
        0 ≤ (((A.test i).geometry.determination sign p).scale p z).re →
        (A.test i).input z ∈ (C.logarithm sign p p).domain w_log →
        (C.logarithm sign p p).tag w_log = (E i).lift sign p →
        word ∈ R.derivatives →
        SubJetBound (term q w_log) ((A.test i).input z) word
          (K_q * Real.exp (-γ * (((A.test i).geometry.determination sign p).scale p z).re))) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (i : ι) (z : ℂ) (w_log : (C.logarithm sign p p).Representative)
        (word : List (ComplexDerivativeSlot (n + k))),
        z ∈ ((A.test i).geometry.room sign p).belowSide →
        B.threshold.Ready (A.test i).path z.re →
        0 ≤ (((A.test i).geometry.determination sign p).scale p z).re →
        (A.test i).input z ∈ (C.logarithm sign p p).domain w_log →
        (C.logarithm sign p p).tag w_log = (E i).lift sign p →
        word ∈ R.derivatives →
        SubJetBound (fun y => ∑ q ∈ s, term q w_log y) ((A.test i).input z) word
          (K * Real.exp (-γ * (((A.test i).geometry.determination sign p).scale p z).re)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, ?_⟩
    intro i z w_log word _ _ _ _ _ _
    simp only [Finset.sum_empty, zero_mul]
    exact subJetBound_zero ((A.test i).input z) word
  | @insert q₀ s hq₀ ih =>
    obtain ⟨K₀, hK₀0, hK₀⟩ := hterm_bound q₀ (Finset.mem_insert_self q₀ s)
    obtain ⟨Ks, hKs0, hKs⟩ := ih
      (fun q hq => hterm_smooth q (Finset.mem_insert_of_mem hq))
      (fun q hq => hterm_bound q (Finset.mem_insert_of_mem hq))
    refine ⟨K₀ + Ks, add_nonneg hK₀0 hKs0, ?_⟩
    intro i z w_log word hz hready hY0 hx_log htag_log hword
    have hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
      BandRoom.belowSide_subset_domain _ hz
    let U := ordBallPreimage C p l R ∩ (C.logarithm sign p p).domain w_log
    have hU_open : IsOpen U :=
      (isOpen_ordBallPreimage C p l R).inter ((C.logarithm sign p p).domain_open w_log)
    have hx_U : (A.test i).input z ∈ U :=
      ⟨input_mem_ordBallPreimage C p l hW A i sign p hz_dom, hx_log⟩
    have h0_sm := hterm_smooth q₀ (Finset.mem_insert_self q₀ s) w_log
    have hs_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ q ∈ s, term q w_log y) U :=
      ContDiffOn.sum fun q hq => hterm_smooth q (Finset.mem_insert_of_mem hq) w_log
    have b0 := hK₀ i z w_log word hz hready hY0 hx_log htag_log hword
    have bs := hKs i z w_log word hz hready hY0 hx_log htag_log hword
    have badd := subJetBound_add hU_open h0_sm hs_sm hx_U b0 bs
    simpa [Finset.sum_insert hq₀, add_mul] using badd

private theorem leafPartialSum_subJetBound (C : PacketCore Tag F n b)
    (p : Fin m) (hlast : p.val + 1 = m) (l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (sign : Bool)
    (S : LeafSeries C p l sign)
    (hS_atoms : SeriesAtomsIn S (max 0 t.budget + 1)
      (lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)))
    {c' δ : ℝ} (hc' : c' ≤ max 0 t.budget + 1) (hδ : ∀ a ∈ S.support, δ ≤ a) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (i : ι) (z : ℂ) (w_log : (C.logarithm sign p p).Representative)
        (word : List (ComplexDerivativeSlot (n + k))),
        z ∈ ((A.test i).geometry.room sign p).belowSide →
        B.threshold.Ready (A.test i).path z.re →
        0 ≤ (((A.test i).geometry.determination sign p).scale p z).re →
        (A.test i).input z ∈ (C.logarithm sign p p).domain w_log →
        (C.logarithm sign p p).tag w_log = (E i).lift sign p →
        word ∈ R.derivatives →
        SubJetBound (leafPartialSum S w_log c') ((A.test i).input z) word
          (K * Real.exp (-δ * (((A.test i).geometry.determination sign p).scale p z).re)) := by
  classical
  refine exists_subJetBound_finset_sum C p l hW A E B sign δ (S.terms c')
    (fun a w_log y => leafWeight C sign p w_log a y * (S.coef a).ord.value (ordinaryProjection y))
    (fun a ha w_log => ?_) (fun a ha => ?_)
  · have ha_lt : a < max 0 t.budget + 1 := lt_of_lt_of_le ((S.mem_terms c' a).mp ha).2 hc'
    exact (leafWeight_smooth C sign p w_log a Set.inter_subset_right).mul
      ((leafCoef_smooth_on_preimage_ball C p l R t ht sign (S.coef a)
        (hS_atoms a ha_lt)).mono Set.inter_subset_left)
  · obtain ⟨ha_supp, ha_lt⟩ := (S.mem_terms c' a).mp ha
    exact leafTerm_subJetBound C p hlast l hW A E B t ht sign (hδ a ha_supp) (S.coef a)
      (hS_atoms a (lt_of_lt_of_le ha_lt hc'))

private theorem leafPartialSum_mul_sub_subJetBound (C : PacketCore Tag F n b)
    (p : Fin m) (hlast : p.val + 1 = m) (l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (sign : Bool)
    (S₁ S₂ : LeafSeries C p l sign)
    (hS₁ : SeriesAtomsIn S₁ (max 0 t.budget + 1)
      (lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)))
    (hS₂ : SeriesAtomsIn S₂ (max 0 t.budget + 1)
      (lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)))
    {c' : ℝ} (hc' : c' ≤ max 0 t.budget + 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (i : ι) (z : ℂ) (w_log : (C.logarithm sign p p).Representative)
        (word : List (ComplexDerivativeSlot (n + k))),
        z ∈ ((A.test i).geometry.room sign p).belowSide →
        B.threshold.Ready (A.test i).path z.re →
        0 ≤ (((A.test i).geometry.determination sign p).scale p z).re →
        (A.test i).input z ∈ (C.logarithm sign p p).domain w_log →
        (C.logarithm sign p p).tag w_log = (E i).lift sign p →
        word ∈ R.derivatives →
        SubJetBound (fun y => leafPartialSum S₁ w_log c' y * leafPartialSum S₂ w_log c' y -
            leafPartialSum (S₁.mul S₂) w_log c' y)
          ((A.test i).input z) word
          (K * Real.exp (-c' * (((A.test i).geometry.determination sign p).scale p z).re)) := by
  classical
  let P_ge := (S₁.terms c' ×ˢ S₂.terms c').filter fun q => c' ≤ q.1 + q.2
  have h_prod_atoms : ∀ q ∈ P_ge, ∀ b₀ ∈ ((S₁.coef q.1).mul (S₂.coef q.2)).atoms,
      b₀ ∈ lastExpCutoffAtoms C p l sign (max 0 t.budget + 1) := by
    intro q hq b₀ hb₀
    obtain ⟨hq_mem, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_mem
    have h1_lt : q.1 < max 0 t.budget + 1 := lt_of_lt_of_le ((S₁.mem_terms c' q.1).mp hq1).2 hc'
    have h2_lt : q.2 < max 0 t.budget + 1 := lt_of_lt_of_le ((S₂.mem_terms c' q.2).mp hq2).2 hc'
    simp only [LeafCoef.mul, List.mem_append] at hb₀
    rcases hb₀ with hb₀ | hb₀
    · exact hS₁ q.1 h1_lt b₀ hb₀
    · exact hS₂ q.2 h2_lt b₀ hb₀
  obtain ⟨K, hK0, hK⟩ := exists_subJetBound_finset_sum C p l hW A E B sign c' P_ge
    (fun q w_log y => leafWeight C sign p w_log (q.1 + q.2) y *
      ((S₁.coef q.1).mul (S₂.coef q.2)).ord.value (ordinaryProjection y))
    (fun q hq w_log =>
      (leafWeight_smooth C sign p w_log (q.1 + q.2) Set.inter_subset_right).mul
        ((leafCoef_smooth_on_preimage_ball C p l R t ht sign ((S₁.coef q.1).mul (S₂.coef q.2))
          (h_prod_atoms q hq)).mono Set.inter_subset_left))
    (fun q hq => by
      have hq_ge : c' ≤ q.1 + q.2 := (Finset.mem_filter.mp hq).2
      exact leafTerm_subJetBound C p hlast l hW A E B t ht sign hq_ge
        ((S₁.coef q.1).mul (S₂.coef q.2)) (h_prod_atoms q hq))
  refine ⟨K, hK0, ?_⟩
  intro i z w_log word hz hready hY0 hx_log htag_log hword
  have hfn : (fun y => leafPartialSum S₁ w_log c' y * leafPartialSum S₂ w_log c' y -
      leafPartialSum (S₁.mul S₂) w_log c' y) =
    fun y => ∑ q ∈ P_ge, leafWeight C sign p w_log (q.1 + q.2) y *
      ((S₁.coef q.1).mul (S₂.coef q.2)).ord.value (ordinaryProjection y) := by
    funext y
    exact leafPartialSum_mul_sub S₁ S₂ w_log c' y
  rw [hfn]
  exact hK i z w_log word hz hready hY0 hx_log htag_log hword

private theorem pow_sub_leafPartialSum_subJetBound (C : PacketCore Tag F n b)
    (p : Fin m) (hlast : p.val + 1 = m) (l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (sign : Bool)
    (S : LeafSeries C p l sign)
    (hS : SeriesAtomsIn S (max 0 t.budget + 1)
      (lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)))
    {c' : ℝ} (hc'0 : 0 < c') (hc' : c' ≤ max 0 t.budget + 1) (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (i : ι) (z : ℂ) (w_log : (C.logarithm sign p p).Representative)
        (word : List (ComplexDerivativeSlot (n + k))),
        z ∈ ((A.test i).geometry.room sign p).belowSide →
        B.threshold.Ready (A.test i).path z.re →
        0 ≤ (((A.test i).geometry.determination sign p).scale p z).re →
        (A.test i).input z ∈ (C.logarithm sign p p).domain w_log →
        (C.logarithm sign p p).tag w_log = (E i).lift sign p →
        word ∈ R.derivatives →
        SubJetBound (fun y => (leafPartialSum S w_log c' y) ^ d -
            leafPartialSum (S.pow d) w_log c' y)
          ((A.test i).input z) word
          (K * Real.exp (-c' * (((A.test i).geometry.determination sign p).scale p z).re)) := by
  induction d with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro i z w_log word _ _ _ _ _ _
    have hfn : (fun y => (leafPartialSum S w_log c' y) ^ 0 -
        leafPartialSum (S.pow 0) w_log c' y) = fun _ => 0 := by
      funext y
      change 1 - leafPartialSum (LeafSeries.constant C p l sign 1) w_log c' y = 0
      rw [leafPartialSum_constant C p l sign 1 w_log hc'0 y, sub_self]
    rw [hfn, zero_mul]
    exact subJetBound_zero ((A.test i).input z) word
  | succ d ih =>
    obtain ⟨K_d, hKd0, hKd⟩ := ih
    obtain ⟨K_1, hK1_0, hK1⟩ := leafPartialSum_subJetBound C p hlast l hW A E B t ht sign S hS
      hc' (fun a ha => S.nonneg a ha)
    have hpow_atoms : SeriesAtomsIn (S.pow d) (max 0 t.budget + 1)
        (lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)) :=
      seriesAtomsIn_pow hS d
    obtain ⟨K_m, hKm0, hKm⟩ := leafPartialSum_mul_sub_subJetBound C p hlast l hW A E B t ht sign
      (S.pow d) S hpow_atoms hS hc'
    let K_next : ℝ := (2 : ℝ) ^ (wordBound R) * K_d * K_1 + K_m
    have hKnext0 : 0 ≤ K_next := by positivity
    refine ⟨K_next, hKnext0, ?_⟩
    intro i z w_log word hz hready hY0 hx_log htag_log hword
    have hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
      BandRoom.belowSide_subset_domain _ hz
    let U := ordBallPreimage C p l R ∩ (C.logarithm sign p p).domain w_log
    have hU_open : IsOpen U :=
      (isOpen_ordBallPreimage C p l R).inter ((C.logarithm sign p p).domain_open w_log)
    have hx_U : (A.test i).input z ∈ U :=
      ⟨input_mem_ordBallPreimage C p l hW A i sign p hz_dom, hx_log⟩
    have hS_sm := leafPartialSum_smooth C p l R t ht sign S hS hc' w_log
    have hSd_sm := leafPartialSum_smooth C p l R t ht sign (S.pow d) hpow_atoms hc' w_log
    have hSd1_sm := leafPartialSum_smooth C p l R t ht sign (S.pow (d + 1))
      (seriesAtomsIn_pow hS (d + 1)) hc' w_log
    have hdiff_d_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => (leafPartialSum S w_log c' y) ^ d - leafPartialSum (S.pow d) w_log c' y) U :=
      (hS_sm.pow d).sub hSd_sm
    have hmul_sub_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => leafPartialSum (S.pow d) w_log c' y * leafPartialSum S w_log c' y -
          leafPartialSum ((S.pow d).mul S) w_log c' y) U :=
      (hSd_sm.mul hS_sm).sub hSd1_sm
    have b_d := hKd i z w_log word hz hready hY0 hx_log htag_log hword
    have b_1 : SubJetBound (leafPartialSum S w_log c') ((A.test i).input z) word K_1 := by
      have b0 := hK1 i z w_log word hz hready hY0 hx_log htag_log hword
      simpa using b0
    have b_prod := subJetBound_mul hU_open hdiff_d_sm hS_sm hx_U b_d b_1
    have b_m := hKm i z w_log word hz hready hY0 hx_log htag_log hword
    have b_sum := subJetBound_add hU_open (hdiff_d_sm.mul hS_sm) hmul_sub_sm hx_U b_prod b_m
    have hfn : (fun y => (leafPartialSum S w_log c' y) ^ (d + 1) -
        leafPartialSum (S.pow (d + 1)) w_log c' y) =
      fun y => ((leafPartialSum S w_log c' y) ^ d - leafPartialSum (S.pow d) w_log c' y) *
          leafPartialSum S w_log c' y +
        (leafPartialSum (S.pow d) w_log c' y * leafPartialSum S w_log c' y -
          leafPartialSum ((S.pow d).mul S) w_log c' y) := by
      funext y
      change (leafPartialSum S w_log c' y) ^ (d + 1) -
        leafPartialSum ((S.pow d).mul S) w_log c' y = _
      rw [pow_succ]
      ring
    rw [hfn]
    set Y := (((A.test i).geometry.determination sign p).scale p z).re
    have h2pow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ (wordBound R) :=
      pow_le_pow_right₀ (by norm_num) (length_le_wordBound (R := R) hword)
    refine b_sum.mono ?_
    have hprod_le : (2 : ℝ) ^ word.length * (K_d * Real.exp (-c' * Y)) * K_1 ≤
        ((2 : ℝ) ^ (wordBound R) * K_d * K_1) * Real.exp (-c' * Y) := by
      calc
        (2 : ℝ) ^ word.length * (K_d * Real.exp (-c' * Y)) * K_1 =
            ((2 : ℝ) ^ word.length * K_d * K_1) * Real.exp (-c' * Y) := by ring
        _ ≤ ((2 : ℝ) ^ (wordBound R) * K_d * K_1) * Real.exp (-c' * Y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2pow hKd0) hK1_0)
            (Real.exp_nonneg _)
    dsimp only [K_next]
    linarith

private theorem exp_posPart_sub_leafPartialSum_subJetBound (C : PacketCore Tag F n b)
    (p : Fin m) (hlast : p.val + 1 = m) (l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (sign : Bool)
    (S : LeafSeries C p l sign) (hS_pos : S.Positive)
    (hS_atoms : SeriesAtomsIn S (max 0 t.budget + 1)
      (lastExpCutoffAtoms C p l sign (max 0 t.budget + 1)))
    {c' : ℝ} (hc'0 : 0 < c') (hc' : c' ≤ max 0 t.budget + 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (i : ι) (z : ℂ) (w_log : (C.logarithm sign p p).Representative)
        (word : List (ComplexDerivativeSlot (n + k))),
        z ∈ ((A.test i).geometry.room sign p).belowSide →
        B.threshold.Ready (A.test i).path z.re →
        0 ≤ (((A.test i).geometry.determination sign p).scale p z).re →
        (A.test i).input z ∈ (C.logarithm sign p p).domain w_log →
        (C.logarithm sign p p).tag w_log = (E i).lift sign p →
        word ∈ R.derivatives →
        SubJetBound (fun y => Complex.exp (leafPartialSum S w_log c' y) -
            leafPartialSum (S.exp hS_pos) w_log c' y)
          ((A.test i).input z) word
          (K * Real.exp (-c' * (((A.test i).geometry.determination sign p).scale p z).re)) := by
  let δ : ℝ := (S.exists_lower hS_pos).choose
  have hδ0 : 0 < δ := (S.exists_lower hS_pos).choose_spec.1
  have hδ_low : ∀ a ∈ S.support, δ ≤ a := (S.exists_lower hS_pos).choose_spec.2
  let D : ℕ := ⌊c' / δ⌋₊ + 1
  have hc'_le_Dδ : c' ≤ (D : ℝ) * δ := by
    have hlt : c' / δ < (D : ℝ) := by
      dsimp only [D]
      push_cast
      exact Nat.lt_floor_add_one (c' / δ)
    exact ((div_lt_iff₀ hδ0).mp hlt).le
  obtain ⟨K_S, hKS0, hKS⟩ := leafPartialSum_subJetBound C p hlast l hW A E B t ht sign S
    hS_atoms hc' hδ_low
  let M_S : ℝ := max 1 K_S
  have h1MS : 1 ≤ M_S := le_max_left 1 K_S
  have hMS0 : 0 ≤ M_S := zero_le_one.trans h1MS
  let K_tay : ℝ := (2 : ℝ) ^ ((wordBound R) ^ 2) * M_S ^ (wordBound R) * M_S ^ D * Real.exp M_S
  have hKtay0 : 0 ≤ K_tay := by positivity
  obtain ⟨K_sum, hKsum0, hKsum⟩ := exists_subJetBound_finset_sum C p l hW A E B sign c'
    (Finset.range D)
    (fun d w_log y => ((d.factorial : ℂ)⁻¹) *
      ((leafPartialSum S w_log c' y) ^ d - leafPartialSum (S.pow d) w_log c' y))
    (fun d _ w_log => by
      have hS_sm := leafPartialSum_smooth C p l R t ht sign S hS_atoms hc' w_log
      have hSd_sm := leafPartialSum_smooth C p l R t ht sign (S.pow d)
        (seriesAtomsIn_pow hS_atoms d) hc' w_log
      exact contDiffOn_const.mul ((hS_sm.pow d).sub hSd_sm))
    (fun d _ => by
      obtain ⟨K_d, hKd0, hKd⟩ := pow_sub_leafPartialSum_subJetBound C p hlast l hW A E B t ht sign
        S hS_atoms hc'0 hc' d
      refine ⟨‖((d.factorial : ℂ)⁻¹)‖ * K_d, mul_nonneg (norm_nonneg _) hKd0, ?_⟩
      intro i z w_log word hz hready hY0 hx_log htag_log hword
      have hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
        BandRoom.belowSide_subset_domain _ hz
      let U := ordBallPreimage C p l R ∩ (C.logarithm sign p p).domain w_log
      have hU_open : IsOpen U :=
        (isOpen_ordBallPreimage C p l R).inter ((C.logarithm sign p p).domain_open w_log)
      have hx_U : (A.test i).input z ∈ U :=
        ⟨input_mem_ordBallPreimage C p l hW A i sign p hz_dom, hx_log⟩
      have hS_sm := leafPartialSum_smooth C p l R t ht sign S hS_atoms hc' w_log
      have hSd_sm := leafPartialSum_smooth C p l R t ht sign (S.pow d)
        (seriesAtomsIn_pow hS_atoms d) hc' w_log
      have b_d := hKd i z w_log word hz hready hY0 hx_log htag_log hword
      have b_cmul := subJetBound_const_mul hU_open ((d.factorial : ℂ)⁻¹)
        ((hS_sm.pow d).sub hSd_sm) hx_U b_d
      simpa [mul_assoc] using b_cmul)
  refine ⟨K_tay + K_sum, add_nonneg hKtay0 hKsum0, ?_⟩
  intro i z w_log word hz hready hY0 hx_log htag_log hword
  have hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
    BandRoom.belowSide_subset_domain _ hz
  let U := ordBallPreimage C p l R ∩ (C.logarithm sign p p).domain w_log
  have hU_open : IsOpen U :=
    (isOpen_ordBallPreimage C p l R).inter ((C.logarithm sign p p).domain_open w_log)
  have hx_U : (A.test i).input z ∈ U :=
    ⟨input_mem_ordBallPreimage C p l hW A i sign p hz_dom, hx_log⟩
  have hS_sm := leafPartialSum_smooth C p l R t ht sign S hS_atoms hc' w_log
  set Y := (((A.test i).geometry.determination sign p).scale p z).re
  have hexp_δ_le_1 : Real.exp (-δ * Y) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have bS_raw := hKS i z w_log word hz hready hY0 hx_log htag_log hword
  have bS : SubJetBound (leafPartialSum S w_log c') ((A.test i).input z) word
      (M_S * Real.exp (-δ * Y)) :=
    bS_raw.mono (mul_le_mul_of_nonneg_right (le_max_right 1 K_S) (Real.exp_nonneg _))
  have hM_cur_le : M_S * Real.exp (-δ * Y) ≤ M_S :=
    mul_le_of_le_one_right hMS0 hexp_δ_le_1
  have b_tay_raw := subJetBound_exp_sub_taylor hU_open hS_sm hx_U D
    (mul_nonneg hMS0 (Real.exp_nonneg _)) bS
  have b_tay : SubJetBound
      (fun y => Complex.exp (leafPartialSum S w_log c' y) -
        exponentialTaylor D (leafPartialSum S w_log c' y))
      ((A.test i).input z) word (K_tay * Real.exp (-c' * Y)) := by
    refine b_tay_raw.mono ?_
    have hlen : word.length ≤ wordBound R := length_le_wordBound (R := R) hword
    have h2pow : (2 : ℝ) ^ (word.length ^ 2) ≤ (2 : ℝ) ^ ((wordBound R) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hlen 2)
    have hmax_le : max 1 (M_S * Real.exp (-δ * Y)) ≤ M_S := max_le h1MS hM_cur_le
    have hmax_pow : (max 1 (M_S * Real.exp (-δ * Y))) ^ word.length ≤ M_S ^ (wordBound R) :=
      (pow_le_pow_left₀ (by positivity) hmax_le word.length).trans
        (pow_le_pow_right₀ h1MS hlen)
    have hpowD : (M_S * Real.exp (-δ * Y)) ^ D ≤ M_S ^ D * Real.exp (-c' * Y) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hMS0 D)
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexpM : Real.exp (M_S * Real.exp (-δ * Y)) ≤ Real.exp M_S :=
      Real.exp_le_exp.mpr hM_cur_le
    have h12 : (2 : ℝ) ^ (word.length ^ 2) * (max 1 (M_S * Real.exp (-δ * Y))) ^ word.length ≤
        (2 : ℝ) ^ ((wordBound R) ^ 2) * M_S ^ (wordBound R) :=
      mul_le_mul h2pow hmax_pow (by positivity) (by positivity)
    have h123 : (2 : ℝ) ^ (word.length ^ 2) * (max 1 (M_S * Real.exp (-δ * Y))) ^ word.length *
          (M_S * Real.exp (-δ * Y)) ^ D ≤
        (2 : ℝ) ^ ((wordBound R) ^ 2) * M_S ^ (wordBound R) * (M_S ^ D * Real.exp (-c' * Y)) :=
      mul_le_mul h12 hpowD (by positivity) (by positivity)
    calc
      (2 : ℝ) ^ (word.length ^ 2) * (max 1 (M_S * Real.exp (-δ * Y))) ^ word.length *
          (M_S * Real.exp (-δ * Y)) ^ D * Real.exp (M_S * Real.exp (-δ * Y)) ≤
        ((2 : ℝ) ^ ((wordBound R) ^ 2) * M_S ^ (wordBound R) *
          (M_S ^ D * Real.exp (-c' * Y))) * Real.exp M_S :=
        mul_le_mul h123 hexpM (Real.exp_nonneg _) (by positivity)
      _ = K_tay * Real.exp (-c' * Y) := by dsimp only [K_tay]; ring
  have b_sum := hKsum i z w_log word hz hready hY0 hx_log htag_log hword
  have h_tay_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (leafPartialSum S w_log c' y) -
        exponentialTaylor D (leafPartialSum S w_log c' y)) U :=
    hS_sm.cexp.sub ((exponentialTaylor_smooth D).comp_contDiffOn hS_sm)
  have h_sum_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ d ∈ Finset.range D, ((d.factorial : ℂ)⁻¹) *
        ((leafPartialSum S w_log c' y) ^ d - leafPartialSum (S.pow d) w_log c' y)) U := by
    refine ContDiffOn.sum fun d _ => ?_
    have hSd_sm := leafPartialSum_smooth C p l R t ht sign (S.pow d)
      (seriesAtomsIn_pow hS_atoms d) hc' w_log
    exact contDiffOn_const.mul ((hS_sm.pow d).sub hSd_sm)
  have b_tot := subJetBound_add hU_open h_tay_sm h_sum_sm hx_U b_tay b_sum
  have hfn : (fun y => Complex.exp (leafPartialSum S w_log c' y) -
      leafPartialSum (S.exp hS_pos) w_log c' y) =
    fun y => (Complex.exp (leafPartialSum S w_log c' y) -
        exponentialTaylor D (leafPartialSum S w_log c' y)) +
      ∑ d ∈ Finset.range D, ((d.factorial : ℂ)⁻¹) *
        ((leafPartialSum S w_log c' y) ^ d - leafPartialSum (S.pow d) w_log c' y) := by
    funext y
    have hloc : leafPartialSum (S.exp hS_pos) w_log c' y =
        ∑ d ∈ Finset.range D, ((d.factorial : ℂ)⁻¹) * leafPartialSum (S.pow d) w_log c' y := by
      have h1 := leafPartialSum_locSum
        (fun d => LeafSeries.scale ((d.factorial : ℂ)⁻¹) (S.pow d))
        δ hδ0 (LeafSeries.pow_support_lower S hδ_low) w_log hc'0 y
      exact h1.trans (Finset.sum_congr rfl fun d _ =>
        leafPartialSum_scale ((d.factorial : ℂ)⁻¹) (S.pow d) w_log c' y)
    have htay : exponentialTaylor D (leafPartialSum S w_log c' y) =
        ∑ d ∈ Finset.range D, ((d.factorial : ℂ)⁻¹) * (leafPartialSum S w_log c' y) ^ d := by
      unfold exponentialTaylor
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    have hsum_eq : (∑ d ∈ Finset.range D,
        ((d.factorial : ℂ)⁻¹) *
          ((leafPartialSum S w_log c' y) ^ d - leafPartialSum (S.pow d) w_log c' y)) =
      (∑ d ∈ Finset.range D, ((d.factorial : ℂ)⁻¹) * (leafPartialSum S w_log c' y) ^ d) -
        (∑ d ∈ Finset.range D, ((d.factorial : ℂ)⁻¹) * leafPartialSum (S.pow d) w_log c' y) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => mul_sub _ _ _
    rw [hloc, htay, hsum_eq]
    ring
  rw [hfn]
  simpa [add_mul] using b_tot

private theorem mem_sum_atoms {C : PacketCore Tag F n b} {fs : List (PacketFormula C)}
    {f : PacketFormula C} (hf : f ∈ fs) {a : PacketAtom C} (ha : a ∈ f.atoms) :
    a ∈ (PacketFormula.sum fs).atoms := by
  induction fs with
  | nil => nomatch hf
  | cons g gs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms, List.mem_append]
    rcases List.mem_cons.mp hf with rfl | hgs
    · exact Or.inl ha
    · exact Or.inr (ih hgs)

private theorem backgroundTransition_subJetBound (C : PacketCore Tag F n b)
    (p : Fin m) (hlast : p.val + 1 = m) (l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (sign : Bool) (budget : ℝ)
    (ht : (⟨sign, p, 0, budget⟩ : TransitionRequest m) ∈ R.transitions) :
    let t : TransitionRequest m := ⟨sign, p, 0, budget⟩
    let T_bg := B.background_transition l sign p t (hW.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)) ⟨rfl, rfl⟩
    let c' : ℝ := min T_bg.truncation.cutoff (max 0 budget + 1)
    ∀ (i : ι) (z : ℂ) (w_bg : (C.background sign p l).Representative)
      (w_log : (C.logarithm sign p p).Representative)
      (word : List (ComplexDerivativeSlot (n + k))),
      z ∈ ((A.test i).geometry.room sign p).fringe →
      (A.test i).InWindow B.threshold z.re →
      (A.test i).input z ∈ (C.background sign p l).domain w_bg →
      (C.background sign p l).tag w_bg = (E i).lift sign p →
      (A.test i).input z ∈ (C.logarithm sign p p).domain w_log →
      (C.logarithm sign p p).tag w_log = (E i).lift sign p →
      word ∈ R.derivatives →
      SubJetBound (fun y => (C.background sign p l).value w_bg y -
          leafPartialSum (lastBackgroundSeries C p l sign) w_log c' y)
        ((A.test i).input z) word
        (max 0 B.constant *
          Real.exp (-budget * (((A.test i).geometry.determination sign p).scale p z).re)) := by
  intro t T_bg c' i z w_bg w_log word hz hready hx_bg htag_bg hx_log htag_log hword
  have hterms_eq : (lastBackgroundSeries C p l sign).terms c' = T_bg.truncation.terms := by
    ext a
    rw [(lastBackgroundSeries C p l sign).mem_terms, T_bg.truncation.exact_terms]
    change a ∈ (C.backgroundAtlas l).tree.children sign p 0 ∧
        a < min T_bg.truncation.cutoff (max 0 budget + 1) ↔
      a ∈ (C.backgroundAtlas l).tree.children sign p 0 ∧ a < T_bg.truncation.cutoff
    rw [lt_min_iff]
    refine ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, ?_⟩⟩
    exact T_bg.truncation_terms a ((T_bg.truncation.exact_terms a).mpr ⟨h1, h2⟩)
  obtain ⟨W_f, v, hWf_open, hx_Wf, hatoms, _, hjet_f⟩ :=
    (T_bg.evaluation i).local_formula z ⟨hz, hready⟩
  let U_ov := W_f ∩ ordBallPreimage C p l R ∩
    (C.background sign p l).domain w_bg ∩ (C.logarithm sign p p).domain w_log
  have hU_open : IsOpen U_ov :=
    ((hWf_open.inter (isOpen_ordBallPreimage C p l R)).inter
      ((C.background sign p l).domain_open w_bg)).inter
      ((C.logarithm sign p p).domain_open w_log)
  have hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
    BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz)
  have hx_U : (A.test i).input z ∈ U_ov :=
    ⟨⟨⟨hx_Wf, input_mem_ordBallPreimage C p l hW A i sign p hz_dom⟩, hx_bg⟩, hx_log⟩
  have hcongr : (fun y => (C.background sign p l).value w_bg y -
        leafPartialSum (lastBackgroundSeries C p l sign) w_log c' y) =ᶠ[nhds ((A.test i).input z)]
      (PacketFormula.backgroundTransition l sign p T_bg.truncation.terms.toList).eval v := by
    refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds hx_U) fun y hy => ?_
    rcases hy with ⟨⟨⟨hy_Wf, hy_ord⟩, hy_bg⟩, hy_log⟩
    have hbg_atom : PacketAtom.background sign p l ∈
        (PacketFormula.backgroundTransition (C := C) l sign p T_bg.truncation.terms.toList).atoms := by
      simp [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
        PacketFormula.atoms]
    obtain ⟨r_bg, htag_rbg, hdom_rbg, heq_rbg⟩ := hatoms (.background sign p l) hbg_atom
    have hbg_val : v (.background sign p l) y = (C.background sign p l).value w_bg y := by
      rw [heq_rbg hy_Wf]
      have htag_eq : (C.background sign p l).tag r_bg = (C.background sign p l).tag w_bg :=
        htag_rbg.trans (((E i).background_lift sign p l).trans htag_bg.symm)
      exact (C.background sign p l).overlap r_bg w_bg htag_eq ⟨hdom_rbg hy_Wf, hy_bg⟩
    have hsum_val : leafPartialSum (lastBackgroundSeries C p l sign) w_log c' y =
        (PacketFormula.sum (T_bg.truncation.terms.toList.map fun a : ℝ =>
          PacketFormula.mul
            (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom (.logarithm sign p p)))))
            (.atom (.backgroundRaw l sign (PacketLabel.child p 0 a))))).eval v y := by
      rw [Hilbert16.PacketCalculus.formula_sum_eval, List.map_map, Function.comp_def,
        finset_sum_toList_map]
      unfold leafPartialSum
      rw [hterms_eq]
      refine Finset.sum_congr rfl fun a ha => ?_
      let term_f : PacketFormula C :=
        PacketFormula.mul
          (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom (.logarithm sign p p)))))
          (.atom (.backgroundRaw l sign (PacketLabel.child p 0 a)))
      have hterm_mem : term_f ∈ T_bg.truncation.terms.toList.map fun a' : ℝ =>
          PacketFormula.mul
            (.exp (.mul (.constant (-(a' : ℂ))) (.exp (.atom (.logarithm sign p p)))))
            (.atom (.backgroundRaw l sign (PacketLabel.child p 0 a'))) :=
        List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
      have hlog_atom : PacketAtom.logarithm sign p p ∈
          (PacketFormula.backgroundTransition (C := C) l sign p T_bg.truncation.terms.toList).atoms := by
        unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
        simp only [PacketFormula.atoms, List.nil_append, List.singleton_append, List.mem_cons]
        refine Or.inr (mem_sum_atoms hterm_mem ?_)
        simp [term_f, PacketFormula.atoms]
      have hchild_atom : PacketAtom.backgroundRaw l sign (PacketLabel.child p 0 a) ∈
          (PacketFormula.backgroundTransition (C := C) l sign p T_bg.truncation.terms.toList).atoms := by
        unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
        simp only [PacketFormula.atoms, List.nil_append, List.singleton_append, List.mem_cons]
        refine Or.inr (mem_sum_atoms hterm_mem ?_)
        simp [term_f, PacketFormula.atoms]
      obtain ⟨r_log, htag_rlog, hdom_rlog, heq_rlog⟩ := hatoms (.logarithm sign p p) hlog_atom
      obtain ⟨r_ch, htag_rch, hdom_rch, heq_rch⟩ :=
        hatoms (.backgroundRaw l sign (PacketLabel.child p 0 a)) hchild_atom
      have hlog_eq : v (.logarithm sign p p) y = (C.logarithm sign p p).value w_log y := by
        rw [heq_rlog hy_Wf]
        have htag_eq : (C.logarithm sign p p).tag r_log = (C.logarithm sign p p).tag w_log :=
          htag_rlog.trans (((E i).logarithm_lift sign p p).trans htag_log.symm)
        exact (C.logarithm sign p p).overlap r_log w_log htag_eq ⟨hdom_rlog hy_Wf, hy_log⟩
      have ha_supp : a ∈ (C.backgroundAtlas l).tree.children sign p 0 :=
        ((T_bg.truncation.exact_terms a).mp ha).1
      have ha_lt : a < max 0 t.budget + 1 := T_bg.truncation_terms a ha
      have hb0_cut : a ∈ lastExpCutoffAtoms C p l sign (max 0 t.budget + 1) := by
        unfold lastExpCutoffAtoms
        refine List.mem_cons_of_mem 0 (List.mem_append_left _ ?_)
        rw [Finset.mem_toList, Set.Finite.mem_toFinset]
        exact ⟨ha_supp, ha_lt.le⟩
      have hrad : lastExpRadius C p l R ≤ atomRadius C p l (sign, a) :=
        lastExpRadius_le_of_mem C p l R (cutoffAtoms_mem_lastExpAtoms C p l R t ht sign hb0_cut)
      have hy_cball : ordinaryProjection y ∈
          Metric.closedBall (germPoint b) (3 * lastExpRadius C p l R) := by
        have hpos := lastExpRadius_pos C p l R
        exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy_ord)
      have hy_coeff_dom : ordinaryProjection y ∈
          ((C.backgroundAtlas l).coefficient sign (lastLeaf p a)).domain :=
        closedBall_subset_bg_domain_of_le C p l sign a hrad hy_cball
      have hch_eq : v (.backgroundRaw l sign (PacketLabel.child p 0 a)) y =
          (((lastBackgroundSeries C p l sign).coef a).ord.value (ordinaryProjection y)) := by
        rw [heq_rch hy_Wf]
        dsimp only [lastBackgroundSeries]
        rw [ite_eq_left ha_supp]
        dsimp only [LeafCoef.background]
        have hdom_ch : y ∈ ((C.backgroundAtlas l).raw sign (PacketLabel.child p 0 a)).domain r_ch :=
          hdom_rch hy_Wf
        clear htag_rch hdom_rch heq_rch
        revert r_ch
        rw [child_zero_eq_leaf p hlast a]
        intro r_ch hdom_ch
        exact (C.backgroundAtlas l).terminal_identity sign (lastLeaf p a) r_ch y hdom_ch
          hy_coeff_dom
      change leafWeight C sign p w_log a y *
          ((lastBackgroundSeries C p l sign).coef a).ord.value (ordinaryProjection y) =
        Complex.exp (-(a : ℂ) * Complex.exp (v (.logarithm sign p p) y)) *
          v (.backgroundRaw l sign (PacketLabel.child p 0 a)) y
      rw [hlog_eq, hch_eq]
      rfl
    change (C.background sign p l).value w_bg y -
        leafPartialSum (lastBackgroundSeries C p l sign) w_log c' y =
      v (.background sign p l) y + (-1) *
        (PacketFormula.sum (T_bg.truncation.terms.toList.map fun a : ℝ =>
          PacketFormula.mul
            (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom (.logarithm sign p p)))))
            (.atom (.backgroundRaw l sign (PacketLabel.child p 0 a))))).eval v y
    rw [hbg_val, hsum_val]
    ring
  intro u hu
  rw [independentJet_congr_nhds u hcongr, ← hjet_f u]
  have hu_W : u ∈ W.derivatives := hW.2.2.1 (R.derivatives_sublist word hword u hu)
  have hest := T_bg.estimate i u hu_W z ⟨hz, hready⟩
  exact hest.trans (mul_le_mul_of_nonneg_right (le_max_right 0 B.constant) (Real.exp_nonneg _))

/-! ## Section 6f: Tail Transitions, TailBoundsOn, and `expBackgroundTail_last` -/

private theorem exists_lastExpRaw_root_rep (C : PacketCore Tag F n b) (p l : Fin m)
    (sign : Bool) (w_bg : (C.background sign p l).Representative) :
    ∃ parent : (lastExpRaw C p l sign ⟨p.castSucc, (0 : Space p.val)⟩).Representative,
      (lastExpRaw C p l sign ⟨p.castSucc, (0 : Space p.val)⟩).domain parent =
        (C.background sign p l).domain w_bg ∧
      (lastExpRaw C p l sign ⟨p.castSucc, (0 : Space p.val)⟩).tag parent =
        (C.background sign p l).tag w_bg ∧
      (lastExpRaw C p l sign ⟨p.castSucc, (0 : Space p.val)⟩).value parent =
        fun x => Complex.exp ((C.background sign p l).value w_bg x) := by
  generalize h : lastExpRaw C p l sign ⟨p.castSucc, (0 : Space p.val)⟩ = g
  rw [lastExpRaw_root C p l sign] at h
  subst h
  exact ⟨w_bg, rfl, rfl, rfl⟩

private theorem lastExpRaw_child_zero_value (C : PacketCore Tag F n b) (p : Fin m)
    (hlast : p.val + 1 = m) (l : Fin m) (sign : Bool) (a : ℝ)
    (r : (lastExpRaw C p l sign (PacketLabel.child p (0 : Space p.val) a)).Representative)
    (x : ComplexSpace (n + k)) :
    (lastExpRaw C p l sign (PacketLabel.child p (0 : Space p.val) a)).value r x =
      ((lastExpSeries C p l sign).coef a).ord.value (ordinaryProjection x) := by
  revert r
  rw [lastExpRaw_child_zero C p hlast l sign a]
  intro _
  rfl

private theorem fringe_mem_lastExpEvalDomain_child (C : PacketCore Tag F n b) (p : Fin m)
    (hlast : p.val + 1 = m) (l : Fin m)
    {R W : PacketRequest m n k b} (hW : (lastExpDemand C p l R).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (sign : Bool)
    {a : ℝ} (ha : a ∈ (lastExpSeries C p l sign).terms (max 0 t.budget + 1))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign p).fringe)
    (covered : T.CoverAt E.domain E.backgroundRawDomain z) :
    z ∈ lastExpEvalDomain C p l E sign (PacketLabel.child p (0 : Space p.val) a) := by
  rw [child_zero_eq_leaf p hlast a,
    lastExpEvalDomain_leaf_of_zero_before C p l E sign (lastLeaf p a)
      (fun j hj => lastLeaf_ne p a (Fin.ne_of_lt hj)),
    lastLeaf_self]
  refine ⟨(T.room_ordinary_range hz.1).1, fun b₀ hb₀ => ?_⟩
  have hb₀_cut : b₀ ∈ lastExpCutoffAtoms C p l sign (max 0 t.budget + 1) := by
    unfold lastExpCutoffAtoms
    refine List.mem_cons_of_mem 0 (List.mem_append_right _ ?_)
    rw [List.mem_flatMap]
    exact ⟨a, Finset.mem_toList.mpr ha, hb₀⟩
  have hu_extra :
      (⟨sign, PacketLabel.leaf m (lastLeaf p b₀), some l, p, .fringe⟩ : PacketDomainUse m) ∈
        lastExpExtraUses C p l R := by
    unfold lastExpExtraUses
    refine List.mem_append_right _ ?_
    rw [List.mem_flatMap]
    refine ⟨t, List.mem_append_left _ ht, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨sign, by cases sign <;> simp, List.mem_map.mpr ⟨b₀, hb₀_cut, rfl⟩⟩
  have hu_W :
      (⟨sign, PacketLabel.leaf m (lastLeaf p b₀), some l, p, .fringe⟩ : PacketDomainUse m) ∈
        W.domainUses :=
    hW.2.2.2.1 _ (List.mem_append_right _ hu_extra)
  have hz_bg : z ∈ E.backgroundRawDomain l sign (PacketLabel.leaf m (lastLeaf p b₀)) :=
    covered.2 _ hu_W l rfl (Or.inr (Or.inr rfl)) hz
  have hz_dom : z ∈ (T.geometry.room sign p).domain :=
    BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz)
  have hy_W : T.ordinary.value z ∈ W.ordinary.larger :=
    (T.room_ordinary_range hz_dom).2
  have hy_ball : T.ordinary.value z ∈
      Metric.ball (germPoint b) (2 * lastExpRadius C p l R) :=
    (hW.2.2.2.2.2.2.2.2.2.2.2.2.1 hy_W).2
  have hrad : lastExpRadius C p l R ≤ atomRadius C p l (sign, b₀) :=
    lastExpRadius_le_of_mem C p l R (cutoffAtoms_mem_lastExpAtoms C p l R t ht sign hb₀_cut)
  have hy_cball : T.ordinary.value z ∈
      Metric.closedBall (germPoint b) (3 * lastExpRadius C p l R) := by
    have hpos := lastExpRadius_pos C p l R
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy_ball)
  exact ⟨hz_bg, closedBall_subset_bg_domain_of_le C p l sign b₀ hrad hy_cball⟩

private def tailTransitionMono {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn S V (E i)} {t : TransitionRequest m} {H : RateThreshold m}
    {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (tr : TailTransitionOn S V A E L t H K₁) :
    TailTransitionOn S V A E L t H K₂ where
  truncation := tr.truncation
  truncation_terms := tr.truncation_terms
  remainder := tr.remainder
  local_remainder := tr.local_remainder
  estimate := fun i word hw z hz =>
    (tr.estimate i word hw z hz).trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _))

private theorem lastExpTransition_single (C : PacketCore Tag F n b) (p : Fin m)
    (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p 0 R)
    (W : PacketRequest m n k b) (hW : (lastExpDemand C p l R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) :
    let start : ℝ := 5040 * A.commonBound + A.commonBound ^ 2 +
      ((W.taylorOrder + 2 : ℝ) * A.commonBound) + 1
    let H_trans : RateThreshold m :=
      ⟨(RateExpression.logarithm p, start) :: B.threshold.comparisons⟩
    ∃ K : ℝ, 0 ≤ K ∧
      Nonempty (TailTransitionOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l)
        A E (fun i => lastExpEval C p hp0 hlast l R W hW (A.test i) (E i)) t H_trans K) := by
  classical
  intro start H_trans
  rcases t with ⟨sign, band, pref, budget⟩
  have hband_ge : p ≤ band := (hR.2 ⟨sign, band, pref, budget⟩ ht).1
  have hband : p = band := Fin.ext (by have := band.isLt; have := Fin.le_def.mp hband_ge; omega)
  subst hband
  have hpref : pref = 0 := funext fun j => (hR.2 ⟨sign, p, pref, budget⟩ ht).2 j j.isLt
  subst hpref
  set t₀ : TransitionRequest m := ⟨sign, p, 0, budget⟩
  let T_bg := B.background_transition l sign p t₀
    (hW.2.2.2.2.2.2.1 t₀ (List.mem_append_left _ ht)) ⟨rfl, rfl⟩
  let c' : ℝ := min T_bg.truncation.cutoff (max 0 budget + 1)
  have hc'0 : 0 < c' := lt_min T_bg.cutoff_positive (by positivity)
  have hc'_deeper : budget < c' :=
    lt_min T_bg.truncation.deeper (by linarith [le_max_right 0 budget])
  have hc'_le : c' ≤ max 0 budget + 1 := min_le_right _ _
  let S_bg := lastBackgroundSeries C p l sign
  let S_pos := S_bg.posPart
  have hSbg_atoms : SeriesAtomsIn S_bg (max 0 budget + 1)
      (lastExpCutoffAtoms C p l sign (max 0 budget + 1)) :=
    seriesAtomsIn_lastBackgroundSeries C p l sign (max 0 budget + 1)
  have hSpos_atoms : SeriesAtomsIn S_pos (max 0 budget + 1)
      (lastExpCutoffAtoms C p l sign (max 0 budget + 1)) :=
    seriesAtomsIn_posPart hSbg_atoms
  have hβ0_atoms : ∀ b₀ ∈ (S_bg.coef 0).exp.atoms,
      b₀ ∈ lastExpCutoffAtoms C p l sign (max 0 budget + 1) :=
    fun b₀ hb₀ => hSbg_atoms 0 (by positivity) b₀ hb₀
  obtain ⟨M_β0, h1Mβ0, hMβ0⟩ := leafCoef_subJetBound_of_cutoffAtoms C p l hW A t₀ ht sign
    (S_bg.coef 0).exp hβ0_atoms
  obtain ⟨K_Ppos, hKPpos0, hKPpos⟩ := leafPartialSum_subJetBound C p hlast l hW A E B t₀ ht sign
    S_pos hSpos_atoms hc'_le (fun a ha => S_pos.nonneg a ha)
  let M_Ppos : ℝ := max 1 K_Ppos
  have h1MPpos : 1 ≤ M_Ppos := le_max_left 1 K_Ppos
  let M_expPpos : ℝ := ((wordBound R).factorial : ℝ) * M_Ppos ^ (wordBound R) * Real.exp M_Ppos
  have hMexpPpos0 : 0 ≤ M_expPpos := by positivity
  obtain ⟨K_Pbg, hKPbg0, hKPbg⟩ := leafPartialSum_subJetBound C p hlast l hW A E B t₀ ht sign
    S_bg hSbg_atoms hc'_le (fun a ha => S_bg.nonneg a ha)
  let M_R0 : ℝ := max 1 B.background_jets.choose + K_Pbg
  have h1MR0 : 1 ≤ M_R0 := by
    have : (1 : ℝ) ≤ max 1 B.background_jets.choose := le_max_left 1 _
    linarith
  let C_R : ℝ := (2 : ℝ) ^ (wordBound R) * ((wordBound R).factorial : ℝ) *
    M_R0 ^ (wordBound R) * Real.exp M_R0
  have hCR0 : 0 ≤ C_R := by positivity
  let K_bg : ℝ := max 0 B.constant
  have hKbg0 : 0 ≤ K_bg := le_max_left 0 B.constant
  obtain ⟨K_expRem, hKexpRem0, hKexpRem⟩ :=
    exp_posPart_sub_leafPartialSum_subJetBound C p hlast l hW A E B t₀ ht sign
      S_pos (LeafSeries.posPart_positive S_bg) hSpos_atoms hc'0 hc'_le
  let K_tot : ℝ := (2 : ℝ) ^ (wordBound R) * M_β0 *
    ((2 : ℝ) ^ (wordBound R) * (C_R * K_bg) * M_expPpos + K_expRem)
  have hKtot0 : 0 ≤ K_tot := by positivity
  let trunc : PrefixTruncation (lastExpAtlas C p hp0 hlast l).tree sign p 0 budget :=
    { cutoff := c'
      deeper := hc'_deeper
      terms := (lastExpSeries C p l sign).terms c'
      exact_terms := fun a => by
        rw [(lastExpSeries C p l sign).mem_terms]
        change a ∈ (lastExpSeries C p l sign).support ∧ a < c' ↔
          a ∈ (if p = p ∧ (0 : Space p.val) = 0 then (lastExpSeries C p l sign).support else {0}) ∧
            a < c'
        rw [ite_eq_left ⟨rfl, rfl⟩] }
  let rem (i : ι) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
    if hz : z ∈ ((A.test i).geometry.room sign p).fringe then
      let hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
        BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz)
      let w_bg := (((E i).background sign p l).locally_represented z hz_dom).choose_spec.choose
      let w_log := (((E i).logarithm sign p p).locally_represented z hz_dom).choose_spec.choose
      complexIndependentJet word
        (fun x => Complex.exp ((C.background sign p l).value w_bg x) -
          leafPartialSum (lastExpSeries C p l sign) w_log c' x)
        ((A.test i).input z)
    else 0
  refine ⟨K_tot, hKtot0, ⟨{
    truncation := trunc
    truncation_terms := fun a ha => lt_of_lt_of_le (((lastExpSeries C p l sign).mem_terms c' a).mp ha).2 hc'_le
    remainder := rem
    local_remainder := ?_
    estimate := ?_ }⟩⟩
  · intro i z point
    have hz : z ∈ ((A.test i).geometry.room sign p).fringe :=
      (A.test i).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test i) (E i)).room sign p .fringe point.1
    have time : (A.test i).InWindow B.threshold z.re :=
      ⟨(sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 (A.test i).workingAnchor).trans point.2.1,
        fun e he => point.2.2 e (List.mem_cons_of_mem _ he)⟩
    have hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
      BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz)
    let W_bg := (((E i).background sign p l).locally_represented z hz_dom).choose
    let w_bg := (((E i).background sign p l).locally_represented z hz_dom).choose_spec.choose
    have hbg_spec := (((E i).background sign p l).locally_represented z hz_dom).choose_spec.choose_spec
    have hx_bg : (A.test i).input z ∈ (C.background sign p l).domain w_bg :=
      (hbg_spec.2.2.2 z ⟨hbg_spec.2.1, hz_dom⟩).1
    have htag_bg : (C.background sign p l).tag w_bg = (E i).lift sign p :=
      hbg_spec.2.2.1.trans ((E i).background_lift sign p l)
    let W_log := (((E i).logarithm sign p p).locally_represented z hz_dom).choose
    let w_log := (((E i).logarithm sign p p).locally_represented z hz_dom).choose_spec.choose
    have hlog_spec := (((E i).logarithm sign p p).locally_represented z hz_dom).choose_spec.choose_spec
    have hx_log : (A.test i).input z ∈ (C.logarithm sign p p).domain w_log :=
      (hlog_spec.2.2.2 z ⟨hlog_spec.2.1, hz_dom⟩).1
    have htag_log : (C.logarithm sign p p).tag w_log = (E i).lift sign p :=
      hlog_spec.2.2.1.trans ((E i).logarithm_lift sign p p)
    obtain ⟨parent, hparent_dom, hparent_tag, hparent_val⟩ :=
      exists_lastExpRaw_root_rep C p l sign w_bg
    let L_i := lastExpEval C p hp0 hlast l R W hW (A.test i) (E i)
    have hchild_ex : ∀ a : trunc.terms,
        ∃ r : ((lastExpAtlas C p hp0 hlast l).raw sign (PacketLabel.child p 0 a.val)).Representative,
          (A.test i).input z ∈
            ((lastExpAtlas C p hp0 hlast l).raw sign (PacketLabel.child p 0 a.val)).domain r ∧
          ((lastExpAtlas C p hp0 hlast l).raw sign (PacketLabel.child p 0 a.val)).tag r =
            (L_i.raw sign (PacketLabel.child p 0 a.val)).lift := by
      intro a
      have ha_P : a.val ∈ (lastExpSeries C p l sign).terms (max 0 t₀.budget + 1) := by
        obtain ⟨ha_supp, ha_lt⟩ := ((lastExpSeries C p l sign).mem_terms c' a.val).mp a.property
        exact ((lastExpSeries C p l sign).mem_terms _ a.val).mpr ⟨ha_supp, lt_of_lt_of_le ha_lt hc'_le⟩
      have hz_ch : z ∈ L_i.domain sign (PacketLabel.child p 0 a.val) :=
        fringe_mem_lastExpEvalDomain_child C p hlast l hW (E i) t₀ ht sign ha_P hz (B.coverage i z time)
      obtain ⟨W_a, r_a, _, hzW_a, htag_a, hdom_a⟩ :=
        (L_i.raw sign (PacketLabel.child p 0 a.val)).locally_represented z hz_ch
      exact ⟨r_a, (hdom_a z ⟨hzW_a, hz_ch⟩).1, htag_a⟩
    choose child hchild_x hchild_tag using hchild_ex
    let W_set : Set (ComplexSpace (n + k)) :=
      ((lastExpAtlas C p hp0 hlast l).raw sign ⟨p.castSucc, 0⟩).domain parent ∩
      (C.logarithm sign p p).domain w_log ∩
      (⋂ a : trunc.terms,
        ((lastExpAtlas C p hp0 hlast l).raw sign (PacketLabel.child p 0 a.val)).domain (child a))
    have hW_open : IsOpen W_set :=
      ((((lastExpAtlas C p hp0 hlast l).raw sign ⟨p.castSucc, 0⟩).domain_open parent).inter
        ((C.logarithm sign p p).domain_open w_log)).inter
        (isOpen_iInter_of_finite fun a =>
          ((lastExpAtlas C p hp0 hlast l).raw sign (PacketLabel.child p 0 a.val)).domain_open
            (child a))
    have hx_parent : (A.test i).input z ∈
        ((lastExpAtlas C p hp0 hlast l).raw sign ⟨p.castSucc, 0⟩).domain parent := by
      change (A.test i).input z ∈ (lastExpRaw C p l sign ⟨p.castSucc, 0⟩).domain parent
      rwa [hparent_dom]
    have hx_W : (A.test i).input z ∈ W_set :=
      ⟨⟨hx_parent, hx_log⟩, Set.mem_iInter.mpr hchild_x⟩
    refine ⟨W_set, parent, child, w_log, hW_open, hx_W,
      fun x hx => hx.1.1, hparent_tag.trans htag_bg,
      fun a => ⟨fun x hx => Set.mem_iInter.mp hx.2 a, hchild_tag a⟩,
      fun x hx => hx.1.2, htag_log, ?_⟩
    intro word
    dsimp only [rem]
    rw [dite_eq_left hz]
    congr 1
    funext x
    have hval_p : ((lastExpAtlas C p hp0 hlast l).raw sign ⟨p.castSucc, 0⟩).value parent x =
        Complex.exp ((C.background sign p l).value w_bg x) :=
      congrFun hparent_val x
    have hval_sum : (∑ a : trunc.terms,
        Complex.exp (-(a.val : ℂ) * Complex.exp ((C.logarithm sign p p).value w_log x)) *
          ((lastExpAtlas C p hp0 hlast l).raw sign (PacketLabel.child p 0 a.val)).value (child a) x) =
        leafPartialSum (lastExpSeries C p l sign) w_log c' x := by
      unfold leafPartialSum
      change (∑ a : ((lastExpSeries C p l sign).terms c'),
        Complex.exp (-(a.val : ℂ) * Complex.exp ((C.logarithm sign p p).value w_log x)) *
          (lastExpRaw C p l sign (PacketLabel.child p 0 a.val)).value (child a) x) = _
      have hcongr_sum : ∀ a : ((lastExpSeries C p l sign).terms c'),
          Complex.exp (-(a.val : ℂ) * Complex.exp ((C.logarithm sign p p).value w_log x)) *
            (lastExpRaw C p l sign (PacketLabel.child p 0 a.val)).value (child a) x =
          leafWeight C sign p w_log a.val x *
            ((lastExpSeries C p l sign).coef a.val).ord.value (ordinaryProjection x) := by
        intro a
        rw [lastExpRaw_child_zero_value C p hlast l sign a.val (child a) x]
        rfl
      rw [Finset.sum_congr rfl fun a _ => hcongr_sum a]
      exact Finset.sum_attach ((lastExpSeries C p l sign).terms c')
        (fun a => leafWeight C sign p w_log a x *
          ((lastExpSeries C p l sign).coef a).ord.value (ordinaryProjection x))
    rw [hval_p, hval_sum]
  · intro i word hword z point
    have hz : z ∈ ((A.test i).geometry.room sign p).fringe :=
      (A.test i).ownerRegion_onTail_subset
        (lastExpEval C p hp0 hlast l R W hW (A.test i) (E i)).room sign p .fringe point.1
    have hready_H : H_trans.Ready (A.test i).path z.re := point.2.2
    dsimp only [rem]
    rw [dite_eq_left hz]
    have hz_below : z ∈ ((A.test i).geometry.room sign p).belowSide :=
      BandRoom.fringe_subset_belowSide _ hz
    have hz_dom : z ∈ ((A.test i).geometry.room sign p).domain :=
      BandRoom.belowSide_subset_domain _ hz_below
    have hlog_start : start ≤ (A.test i).path.referenceLog p z.re :=
      hready_H (RateExpression.logarithm p, start) List.mem_cons_self
    have hready_B : B.threshold.Ready (A.test i).path z.re :=
      fun e he => hready_H e (List.mem_cons_of_mem _ he)
    have hgeom := expBackground_background_le_scale l A i sign p hz_below hlog_start
    set Y := (((A.test i).geometry.determination sign p).scale p z).re
    have hY0 : 0 ≤ Y := zero_le_one.trans hgeom.1
    let w_bg := (((E i).background sign p l).locally_represented z hz_dom).choose_spec.choose
    have hbg_spec := (((E i).background sign p l).locally_represented z hz_dom).choose_spec.choose_spec
    have hx_bg : (A.test i).input z ∈ (C.background sign p l).domain w_bg :=
      (hbg_spec.2.2.2 z ⟨hbg_spec.2.1, hz_dom⟩).1
    have htag_bg : (C.background sign p l).tag w_bg = (E i).lift sign p :=
      hbg_spec.2.2.1.trans ((E i).background_lift sign p l)
    let w_log := (((E i).logarithm sign p p).locally_represented z hz_dom).choose_spec.choose
    have hlog_spec := (((E i).logarithm sign p p).locally_represented z hz_dom).choose_spec.choose_spec
    have hx_log : (A.test i).input z ∈ (C.logarithm sign p p).domain w_log :=
      (hlog_spec.2.2.2 z ⟨hlog_spec.2.1, hz_dom⟩).1
    have htag_log : (C.logarithm sign p p).tag w_log = (E i).lift sign p :=
      hlog_spec.2.2.1.trans ((E i).logarithm_lift sign p p)
    let U := ordBallPreimage C p l R ∩ (C.logarithm sign p p).domain w_log ∩
      (C.background sign p l).domain w_bg
    have hU_open : IsOpen U :=
      ((isOpen_ordBallPreimage C p l R).inter
        ((C.logarithm sign p p).domain_open w_log)).inter
        ((C.background sign p l).domain_open w_bg)
    have hx_U : (A.test i).input z ∈ U :=
      ⟨⟨input_mem_ordBallPreimage C p l hW A i sign p hz_dom, hx_log⟩, hx_bg⟩
    let R_bg (y : ComplexSpace (n + k)) : ℂ :=
      (C.background sign p l).value w_bg y - leafPartialSum S_bg w_log c' y
    let P_pos (y : ComplexSpace (n + k)) : ℂ := leafPartialSum S_pos w_log c' y
    let P_expPos (y : ComplexSpace (n + k)) : ℂ :=
      leafPartialSum (S_pos.exp (LeafSeries.posPart_positive S_bg)) w_log c' y
    let e_β0 (y : ComplexSpace (n + k)) : ℂ :=
      (S_bg.coef 0).exp.ord.value (ordinaryProjection y)
    have hdecomp : (fun y => Complex.exp ((C.background sign p l).value w_bg y) -
        leafPartialSum (lastExpSeries C p l sign) w_log c' y) =
      fun y => e_β0 y * ((Complex.exp (R_bg y) - 1) * Complex.exp (P_pos y) +
        (Complex.exp (P_pos y) - P_expPos y)) := by
      funext y
      have hpos_split := leafPartialSum_posPart S_bg w_log hc'0 y
      have hmul_coef := leafPartialSum_mulCoef (S_bg.coef 0).exp
        (S_pos.exp (LeafSeries.posPart_positive S_bg)) w_log c' y
      have hb_eq : (C.background sign p l).value w_bg y =
          (S_bg.coef 0).ord.value (ordinaryProjection y) + (R_bg y + P_pos y) := by
        dsimp only [R_bg, P_pos]
        rw [hpos_split]
        ring
      have hexp_b : Complex.exp ((C.background sign p l).value w_bg y) =
          e_β0 y * (Complex.exp (R_bg y) * Complex.exp (P_pos y)) := by
        rw [hb_eq, Complex.exp_add, Complex.exp_add]
        rfl
      change Complex.exp ((C.background sign p l).value w_bg y) -
        leafPartialSum (LeafSeries.mulCoef (S_bg.coef 0).exp
          (S_pos.exp (LeafSeries.posPart_positive S_bg))) w_log c' y = _
      rw [hexp_b, hmul_coef]
      ring
    rw [hdecomp]
    have hword_R : word ∈ R.derivatives := hword
    have hlen : word.length ≤ wordBound R := length_le_wordBound (R := R) hword_R
    have h2pow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ (wordBound R) :=
      pow_le_pow_right₀ (by norm_num) hlen
    have heβ0_sm : ContDiffOn ℝ (⊤ : ℕ∞) e_β0 U :=
      (leafCoef_smooth_on_preimage_ball C p l R t₀ ht sign (S_bg.coef 0).exp hβ0_atoms).mono
        (Set.inter_subset_left.trans Set.inter_subset_left)
    have hPbg_sm : ContDiffOn ℝ (⊤ : ℕ∞) (leafPartialSum S_bg w_log c') U :=
      (leafPartialSum_smooth C p l R t₀ ht sign S_bg hSbg_atoms hc'_le w_log).mono
        Set.inter_subset_left
    have hPpos_sm : ContDiffOn ℝ (⊤ : ℕ∞) P_pos U :=
      (leafPartialSum_smooth C p l R t₀ ht sign S_pos hSpos_atoms hc'_le w_log).mono
        Set.inter_subset_left
    have hPexpPos_sm : ContDiffOn ℝ (⊤ : ℕ∞) P_expPos U :=
      (leafPartialSum_smooth C p l R t₀ ht sign (S_pos.exp (LeafSeries.posPart_positive S_bg))
        (seriesAtomsIn_exp (LeafSeries.posPart_positive S_bg) hSpos_atoms) hc'_le w_log).mono
        Set.inter_subset_left
    have hRbg_sm : ContDiffOn ℝ (⊤ : ℕ∞) R_bg U :=
      (((C.background sign p l).smooth w_bg).mono Set.inter_subset_right).sub hPbg_sm
    have b_eβ0 : SubJetBound e_β0 ((A.test i).input z) word M_β0 :=
      hMβ0 i p sign z hz_dom word hword_R
    have b_Ppos : SubJetBound P_pos ((A.test i).input z) word M_Ppos := by
      have b0 := hKPpos i z w_log word hz_below hready_B hY0 hx_log htag_log hword_R
      simpa using b0.mono (mul_le_mul_of_nonneg_right (le_max_right 1 K_Ppos) (Real.exp_nonneg _))
    have b_expPpos : SubJetBound (fun y => Complex.exp (P_pos y)) ((A.test i).input z) word
        M_expPpos := by
      have b0 := subJetBound_exp hU_open hPpos_sm hx_U hlen h1MPpos b_Ppos
      have hexp_le : ‖Complex.exp (P_pos ((A.test i).input z))‖ ≤ Real.exp M_Ppos := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans b_Ppos.value_le)
      exact b0.mono (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have b_Rbg_small : SubJetBound R_bg ((A.test i).input z) word
        (K_bg * Real.exp (-budget * Y)) :=
      backgroundTransition_subJetBound C p hlast l hW A E B sign budget ht i z w_bg w_log word
        hz ⟨(sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1 (A.test i).workingAnchor).trans point.2.1,
          hready_B⟩ hx_bg htag_bg hx_log htag_log hword_R
    have b_Rbg_const : SubJetBound R_bg ((A.test i).input z) word M_R0 := by
      have b_bg := backgroundRep_subJetBound C p l hW A E B i sign l hz_below hready_B
        w_bg hx_bg htag_bg hword_R
      have b_Pbg : SubJetBound (leafPartialSum S_bg w_log c') ((A.test i).input z) word K_Pbg := by
        simpa using hKPbg i z w_log word hz_below hready_B hY0 hx_log htag_log hword_R
      exact subJetBound_sub hU_open
        (((C.background sign p l).smooth w_bg).mono Set.inter_subset_right)
        hPbg_sm hx_U b_bg b_Pbg
    have b_expR_sub_1 : SubJetBound (fun y => Complex.exp (R_bg y) - 1)
        ((A.test i).input z) word ((C_R * K_bg) * Real.exp (-budget * Y)) := by
      have b0 := subJetBound_exp_sub_one_two_bounds hU_open hRbg_sm hx_U
        (mul_nonneg hKbg0 (Real.exp_nonneg _)) h1MR0 b_Rbg_small b_Rbg_const
      refine b0.mono ?_
      have hfact : (word.length.factorial : ℝ) ≤ ((wordBound R).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hlen
      have hMpow : M_R0 ^ word.length ≤ M_R0 ^ (wordBound R) :=
        pow_le_pow_right₀ h1MR0 hlen
      have h12 : (2 : ℝ) ^ word.length * (word.length.factorial : ℝ) ≤
          (2 : ℝ) ^ (wordBound R) * ((wordBound R).factorial : ℝ) :=
        mul_le_mul h2pow hfact (by positivity) (by positivity)
      have h123 : (2 : ℝ) ^ word.length * (word.length.factorial : ℝ) * M_R0 ^ word.length ≤
          (2 : ℝ) ^ (wordBound R) * ((wordBound R).factorial : ℝ) * M_R0 ^ (wordBound R) :=
        mul_le_mul h12 hMpow (by positivity) (by positivity)
      have hC : (2 : ℝ) ^ word.length * (word.length.factorial : ℝ) *
            M_R0 ^ word.length * Real.exp M_R0 ≤ C_R :=
        mul_le_mul_of_nonneg_right h123 (Real.exp_nonneg M_R0)
      calc
        ((2 : ℝ) ^ word.length * (word.length.factorial : ℝ) *
            M_R0 ^ word.length * Real.exp M_R0) * (K_bg * Real.exp (-budget * Y)) ≤
          C_R * (K_bg * Real.exp (-budget * Y)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg hKbg0 (Real.exp_nonneg _))
        _ = (C_R * K_bg) * Real.exp (-budget * Y) := by ring
    have b_term1 : SubJetBound (fun y => (Complex.exp (R_bg y) - 1) * Complex.exp (P_pos y))
        ((A.test i).input z) word
        (((2 : ℝ) ^ (wordBound R) * (C_R * K_bg) * M_expPpos) * Real.exp (-budget * Y)) := by
      have b0 := subJetBound_mul hU_open (hRbg_sm.cexp.sub contDiffOn_const) hPpos_sm.cexp
        hx_U b_expR_sub_1 b_expPpos
      refine b0.mono ?_
      calc
        (2 : ℝ) ^ word.length * ((C_R * K_bg) * Real.exp (-budget * Y)) * M_expPpos =
            ((2 : ℝ) ^ word.length * (C_R * K_bg) * M_expPpos) * Real.exp (-budget * Y) := by ring
        _ ≤ ((2 : ℝ) ^ (wordBound R) * (C_R * K_bg) * M_expPpos) * Real.exp (-budget * Y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2pow (mul_nonneg hCR0 hKbg0)) hMexpPpos0)
            (Real.exp_nonneg _)
    have b_term2 : SubJetBound (fun y => Complex.exp (P_pos y) - P_expPos y)
        ((A.test i).input z) word (K_expRem * Real.exp (-budget * Y)) := by
      have b0 := hKexpRem i z w_log word hz_below hready_B hY0 hx_log htag_log hword_R
      have hexp_le : Real.exp (-c' * Y) ≤ Real.exp (-budget * Y) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact b0.mono (mul_le_mul_of_nonneg_left hexp_le hKexpRem0)
    have b_inner := subJetBound_add hU_open
      ((hRbg_sm.cexp.sub contDiffOn_const).mul hPpos_sm.cexp)
      (hPpos_sm.cexp.sub hPexpPos_sm) hx_U b_term1 b_term2
    have b_outer := subJetBound_mul hU_open heβ0_sm
      (((hRbg_sm.cexp.sub contDiffOn_const).mul hPpos_sm.cexp).add
        (hPpos_sm.cexp.sub hPexpPos_sm)) hx_U b_eβ0 b_inner
    have h_final := b_outer word (List.Sublist.refl word)
    refine h_final.trans ?_
    have h_inner_nonneg : 0 ≤ (((2 : ℝ) ^ (wordBound R) * (C_R * K_bg) * M_expPpos + K_expRem) *
        Real.exp (-budget * Y)) := by positivity
    calc
      (2 : ℝ) ^ word.length * M_β0 *
          (((2 : ℝ) ^ (wordBound R) * (C_R * K_bg) * M_expPpos) * Real.exp (-budget * Y) +
            K_expRem * Real.exp (-budget * Y)) =
        (2 : ℝ) ^ word.length * M_β0 *
          (((2 : ℝ) ^ (wordBound R) * (C_R * K_bg) * M_expPpos + K_expRem) *
            Real.exp (-budget * Y)) := by ring
      _ ≤ (2 : ℝ) ^ (wordBound R) * M_β0 *
          (((2 : ℝ) ^ (wordBound R) * (C_R * K_bg) * M_expPpos + K_expRem) *
            Real.exp (-budget * Y)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2pow (zero_le_one.trans h1Mβ0)) h_inner_nonneg
      _ = K_tot * Real.exp (-budget * Y) := by dsimp only [K_tot]; ring

private theorem lastExpBounds_with_source_controls (C : PacketCore Tag F n b) (p : Fin m)
    (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p 0 R)
    (W : PacketRequest m n k b) (hW : (lastExpDemand C p l R).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hK : PacketLabelGrowth A E (lastExpDemand C p l R) K) :
    ∃ TB : TailBoundsOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l) A E B
      (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)),
      IndependentDerivatives.TailSourceFactorOutput B TB.toTailLabelBoundsOn (1 / 2 : ℝ) := by
  obtain ⟨L_bounds, hsource⟩ := lastExpLabelBounds_with_source_controls C p hp0 hlast l R W hW ι A E B K hK
  let start : ℝ := 5040 * A.commonBound + A.commonBound ^ 2 +
    ((W.taylorOrder + 2 : ℝ) * A.commonBound) + 1
  let H_trans : RateThreshold m :=
    ⟨(RateExpression.logarithm p, start) :: B.threshold.comparisons⟩
  have hH_expr : ∀ e ∈ H_trans.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_cons.mp he with rfl | heB
    · obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons p
      exact ⟨t, ht, hte.symm⟩
    · exact B.threshold_expressions e heB
  obtain ⟨K_trans, _, hK_trans⟩ := exists_uniform_bound_of_list R.transitions
    (fun t M => Nonempty (TailTransitionOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l)
      A E (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a)) t H_trans M))
    (fun _ _ _ hm ⟨tr⟩ => ⟨tailTransitionMono hm tr⟩)
    (fun t ht => lastExpTransition_single C p hp0 hlast l R hR W hW A E B t ht)
  exact ⟨{
    toTailLabelBoundsOn := L_bounds
    transitionThreshold := H_trans
    transitionThreshold_expressions := hH_expr
    transitionConstant := K_trans
    transition := fun t ht => (hK_trans t ht).some }, hsource⟩

private theorem lastExpBounds (C : PacketCore Tag F n b) (p : Fin m)
    (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p 0 R)
    (W : PacketRequest m n k b) (hW : (lastExpDemand C p l R).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hK : PacketLabelGrowth A E (lastExpDemand C p l R) K) :
    Nonempty (TailBoundsOn (tailRequested p 0 R) (lastExpAtlas C p hp0 hlast l) A E B
      (fun a => lastExpEval C p hp0 hlast l R W hW (A.test a) (E a))) := by
  obtain ⟨TB, _⟩ := lastExpBounds_with_source_controls C p hp0 hlast l R hR W hW ι A E B K hK
  exact ⟨TB⟩

/-- Forgetting demands of the test does not change the domains of the last-band exponential tail's
evaluation. Source: 04-calculus.tex:93–109,141–158,315–354. -/
theorem lastExpEval_weaken (C : PacketCore Tag F n b) (p : Fin m) (hp0 : 0 < p.val)
    (hlast : p.val + 1 = m) (l : Fin m) (R : PacketRequest m n k b) (W W' : PacketRequest m n k b)
    (hW : (lastExpDemand C p l R).Refines W) (hW' : (lastExpDemand C p l R).Refines W')
    (h : W.Refines W') (hB : W.backstep = W'.backstep)
    (T : PacketTest F n b W') (E : PacketEvaluation C T) :
    (lastExpEval C p hp0 hlast l R W hW (T.weaken h) (E.weaken h)).domain =
      (lastExpEval C p hp0 hlast l R W' hW' T E).domain := by
  funext sign α
  change lastExpEvalDomain C p l (E.weaken h) sign α = lastExpEvalDomain C p l E sign α
  unfold lastExpEvalDomain
  rw [T.weaken_room_of_backstep h hB]
  rfl

/-- The concrete last-band background exponential tail, with its original
atlas, evaluations, demands and full transition bounds.
Source: 04-calculus.tex:141–158,315–354. -/
def expBackgroundLastTailCoreOf (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)) := {
    atlas := lastExpAtlas C p hp0 hlast l
    root_eq := lastExpRaw_root C p l
    prefix_support := fun sign ν hν j hj => by
      change (if ∀ i : Fin m, i ≠ p → exponentCoordinates m ν i = 0 then
        ((lastExpSeries C p l sign).coef (exponentCoordinates m ν p)).germ else 0) ≠ 0 at hν
      split_ifs at hν with hpre
      · exact hpre j (Fin.ne_of_lt hj)
      · exact absurd rfl hν
    formula := fun sign α _ => lastExpAtlas_formula C p hp0 hlast l sign α
    demand := fun R _ => lastExpDemand C p l R
    demand_refines := fun R _ =>
      ⟨subset_rfl, subset_rfl, subset_rfl,
        fun u hu => List.mem_append_left _ hu, le_rfl, fun _ => le_rfl,
        fun t ht => List.mem_append_left _ ht, subset_rfl, le_rfl, le_rfl, le_rfl,
        Set.inter_subset_left, Set.inter_subset_left, fun _ h => h⟩
    demand_guarded := fun R _ hg => lastExpDemand_guarded C p l R hg
    demand_loose := fun R _ => lastExpDemand_loose C p l R
    demand_raiseSideWeight := fun R _ W => lastExpDemand_raiseSideWeight C p l R W
    demand_transitions := fun L R _ _ => by
      refine (TransitionOrigins.identity L.transitions R.transitions).append ?_
      exact TransitionOrigins.map _ (fun _ => rfl)
    demand_growthExtension := fun L R _ _ h => lastExpDemand_growthExtension C p l h
    demand_mono := fun _ _ _ _ h => lastExpDemand_mono C p l h
    demand_itemFits := (lastExpDemand_itemFits C p l).elim fun X hX => ⟨X, fun L R _ _ h => hX L R h⟩
    demand_floor := (lastExpDemand_floor C p l).elim fun Lst h => ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    evaluate := fun R _ W hW T E => lastExpEval C p hp0 hlast l R W hW T E
    evaluate_weaken := fun R _ W W' hW hW' h hB T E =>
      lastExpEval_weaken C p hp0 hlast l R W W' hW hW' h hB T E
    demand_sameShape := fun _ _ _ _ h => lastExpDemand_sameShape C p l h
    growth_sameShape := fun L L' h K => by simp only [wordBound_sameShape h]
    growth := fun L K => expBackgroundGrowthConst (wordBound L) K
    growth_raiseSideWeight := fun _ _ _ => rfl
    growthOfBase := fun R _ W hW ι A E L _ K _ hK =>
      lastExpGrowth C p hp0 hlast l R W hW ι A E L K hK
    sideNeed := fun _ _ => 0
    sideNeed_raiseSideWeight := fun _ _ _ => rfl
    bounds := fun R hR _ W hW ι A E B K hK _ =>
      lastExpBounds C p hp0 hlast l R hR W hW ι A E B K hK }

/-- The same concrete last-band exponential tail preserves both orders.
Source: 04-calculus.tex:315–354,356–402. -/
theorem expBackgroundLastTailCoreOf_keepsOrders (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (expBackgroundLastTailCoreOf C D p hp0 hlast l).KeepsOrders :=
  fun _ _ => ⟨rfl, rfl⟩

/-- Full bounds for the actual last-band exponential tail retain original
sources with both relative half factors, common precision and reserve.
Source: 03-separation.tex:174–204; 04-calculus.tex:403–489. -/
theorem expBackgroundLastTailCoreOf_factorTransport (C : PacketCore Tag F n b)
    (D : PacketData C) (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    IndependentDerivatives.TailFactorTransport (expBackgroundLastTailCoreOf C D p hp0 hlast l)
      (fun _ => (1 / 2 : ℝ)) := by
  intro R hR hG W hW ι A E B K hK hside
  exact lastExpBounds_with_source_controls C p hp0 hlast l R hR W hW ι A E B K hK

/-- On the last band the background `b_{l,p}` expands in powers of `W_p` with ordinary leaf
coefficients `β_a` (the leaves of the background atlas), so `e^{b_{l,p}} = e^{β_0}
exp(∑_{a>0} W_p^a β_a)` has ordinary leaf coefficients (finite sums of products of the `β_a`
and `e^{β_0}`), and its terminal transitions are those of the background with the finite
exponential remainder. Source: 04-calculus.tex:141–158,315–354; 03-separation.tex:62–76. -/
theorem expBackgroundTail_last (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    ∃ T : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)),
      T.KeepsOrders := by
  exact ⟨expBackgroundLastTailCoreOf C D p hp0 hlast l,
    expBackgroundLastTailCoreOf_keepsOrders C D p hp0 hlast l⟩

end Hilbert16.OwningSymbols
