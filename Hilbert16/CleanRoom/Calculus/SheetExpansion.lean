import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.StagedOrder
import Hilbert16.Retest.PrefixSupport
/-! # The transition of a function read on two adjacent sheets

Two sheets over the same inputs differ by a small correction of positive order in the current symbol. The functions
of the old chart are read on the segments between them. When the equations vanish on the inner sheet and their zero
children vanish on the outer sheet, the correction has the coefficients of the formal implicit recursion, which are
finite formulas on the old chart in the tensors of the children and the inverse linear part, read on the outer sheet.
A function with a differentiated transition at the inner sheet has there the transition with the re-expanded
coefficients, again functions on the old chart read on the outer sheet. The symbol is the current one, at the inner
sheet. All remainders are differentiated and have every order.
Source: `04-calculus.tex:1009–1093`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {I T : Type*} [SemilatticeSup T] [OrderBot T] {d e q : ℕ}

/-- Functions of the old chart read on a graph. -/
def readOn (φ : I → ComplexSpace d → ComplexSpace e) : (I → ComplexSpace e → ℂ) →+* (I → ComplexSpace d → ℂ) where
  toFun u i y := u i (φ i y)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Constant functions. -/
def constantFn (I : Type*) (d : ℕ) : ℂ →+* (I → ComplexSpace d → ℂ) where
  toFun c _ _ := c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Two adjacent sheets over one family of points: the graph of the outer one, the difference of the inner and the
outer one, which has positive order, and the rate of the current symbol on the old chart. They are controlled at the first stage.
Source: `04-calculus.tex:978–1017`. -/
structure SheetPair (H : T → Filter I) (Λ : I → ℝ) (X : I → ComplexSpace d) (j : Fin q → Fin e) where
  stages : Stages H Λ
  outer : I → ComplexSpace d → ComplexSpace e
  outer_smooth : ∀ᶠ i in H ⊥, ∀ l, SmoothAt (fun y => outer i y l) (X i)
  outer_tame : ∀ l s N, JetOrder (H ⊥) Λ X N 0 fun i => slotD s fun y => outer i y l
  step : Fin q → I → ComplexSpace d → ℂ
  gain : ℝ
  gain_pos : 0 < gain
  step_small : ∀ r N, JetOrder (H ⊥) Λ X N gain (step r)
  rate : I → ComplexSpace e → ℂ
  rate_tame : ∀ N, JetOrder (H ⊥) Λ (fun i => segmentPoint outer j step i 1 (X i)) N 0 rate
  rate_value : ∀ᶠ i in H ⊥, (rate i (segmentPoint outer j step i 1 (X i))).re = Λ i

namespace SheetPair

variable {H : T → Filter I} {Λ : I → ℝ} {X : I → ComplexSpace d} {j : Fin q → Fin e} (S : SheetPair H Λ X j)

/-- The graph of the inner sheet. -/
def inner (i : I) (y : ComplexSpace d) : ComplexSpace e := segmentPoint S.outer j S.step i 1 y

/-- Order zero with all derivatives on the segments, and anti-Cauchy–Riemann derivatives of every order in the
unknown coordinates. Source: `04-calculus.tex:943–966,1012–1017`. -/
def Tube (u : I → ComplexSpace e → ℂ) : Prop :=
  Order (fun t => segments (H t)) (fun p => Λ p.1) (fun p => segmentPoint S.outer j S.step p.1 p.2 (X p.1)) 0
    (fun p => u p.1) ∧
  ∀ r, Negligible (fun t => segments (H t)) (fun p => Λ p.1) (fun p => segmentPoint S.outer j S.step p.1 p.2 (X p.1))
    fun p => wirtBar (j r) (u p.1)

theorem at_parameter {H : Filter I} {N : ℕ} {M : ℝ} {u : I → ComplexSpace e → ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : JetOrder (segments H) (fun p => Λ p.1) (fun p => segmentPoint S.outer j S.step p.1 p.2 (X p.1)) N M
      fun p => u p.1) : JetOrder H Λ (fun i => segmentPoint S.outer j S.step i t (X i)) N M u where
  smooth := (eventually_segments.mp h.smooth).mono fun i hi => hi t ht
  word w hw L hL := (eventually_segments.mp (h.word w hw L hL)).mono fun i hi => hi t ht

theorem outer_point (i : I) (y : ComplexSpace d) : segmentPoint S.outer j S.step i 0 y = S.outer i y := by
  simp [segmentPoint]

/-- A function of order zero on the segments has order zero on the outer sheet. -/
theorem Tube.read {u : I → ComplexSpace e → ℂ} (h : S.Tube u) : Order H Λ X 0 (readOn S.outer u) := by
  obtain ⟨t, h⟩ := h.1
  refine ⟨t, fun N => ?_⟩
  have start := S.at_parameter (t := 0) ⟨le_rfl, zero_le_one⟩ (h N)
  simp only [S.outer_point] at start
  exact start.comp (S.stages.large t) (S.stages.first S.outer_smooth t) fun l s =>
    Order.later S.stages bot_le (S.outer_tame l s N)

theorem inner_smooth : ∀ᶠ i in H ⊥, ∀ l, SmoothAt (fun y => S.inner i y l) (X i) := by
  have steps : ∀ᶠ i in H ⊥, ∀ r, SmoothAt (S.step r i) (X i) := eventually_all.mpr fun r => (S.step_small r 0).smooth
  filter_upwards [S.outer_smooth, steps] with i a b l
  refine (a l).add (ContDiffAt.const_smul (1 : ℝ) (ContDiffAt.sum fun r _ => ?_))
  by_cases h : j r = l
  · simpa only [ite_eq_left h] using b r
  · simpa only [ite_eq_right h] using contDiffAt_const

theorem inner_tame (l : Fin e) (s : ComplexDerivativeSlot d) (N : ℕ) :
    JetOrder (H ⊥) Λ X N 0 fun i => slotD s fun y => S.inner i y l := by
  have moved : JetOrder (H ⊥) Λ X (N + 1) 0 fun i y => ∑ r, if j r = l then S.step r i y else 0 := by
    have := JetOrder.sum S.stages.first_large Finset.univ (N := N + 1) (M := 0)
      (u := fun r i y => if j r = l then S.step r i y else 0) fun r _ => by
        by_cases h : j r = l
        · simpa only [ite_eq_left h] using (S.step_small r (N + 1)).mono S.gain_pos.le
        · simp only [ite_eq_right h]
          exact JetOrder.zero (N + 1) 0
    refine this.congr (Eventually.of_forall fun i => Eventually.of_forall fun y => ?_)
    simp only [Finset.sum_apply]
  refine ((S.outer_tame l s N).add S.stages.first_large (moved.slot s)).congr ?_
  filter_upwards [S.outer_smooth, moved.smooth] with i a b
  refine (slotD_add (a l) b s).symm.trans (Eventually.of_forall fun y => ?_)
  refine congrArg (fun f => slotD s f y) (funext fun y => ?_)
  simp [inner, segmentPoint, direction]

/-- A function with an order at the inner sheet has it as a function of the inputs. -/
theorem read_inner {u : I → ComplexSpace e → ℂ} {M : ℝ} (h : Order H Λ (fun i => S.inner i (X i)) M u) :
    Order H Λ X M (readOn S.inner u) := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, fun N => (h N).comp (S.stages.large t) (S.stages.first S.inner_smooth t) fun l s =>
    Order.later S.stages bot_le (S.inner_tame l s N)⟩

/-- The filtered ring of the functions of the inputs with the current symbol, at the inner sheet.
Source: `04-calculus.tex:1006–1017`. -/
def ring : ScaleRing (I → ComplexSpace d → ℂ) where
  order M :=
    { carrier := {u | Order H Λ X M u}
      add_mem' := fun ha hb => ha.add S.stages hb
      zero_mem' := Order.zero M
      neg_mem' := fun ha => ha.neg }
  anti le _ h := h.mono le
  mul_mem ha hb := ha.mul S.stages hb
  scalar := constantFn I d
  scalar_mem _ := .first fun N => JetOrder.bounded S.stages.first_large N (Eventually.of_forall fun _ => le_rfl)
  symbol a i y := Complex.exp (-(a : ℂ) * S.rate i (S.inner i y))
  symbol_mem a := .first fun N => ((S.rate_tame N).comp S.stages.first_large S.inner_smooth fun l s => S.inner_tame l s N).exp
    S.stages.first_large S.rate_value a
  symbol_zero := by
    funext i y
    simp
  symbol_add a b := by
    funext i y
    simp only [Pi.mul_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem mem_order {M : ℝ} {u : I → ComplexSpace d → ℂ} : u ∈ S.ring.order M ↔ Order H Λ X M u := Iff.rfl

/-- The Taylor tensor of a child, a function on the old chart. Source: `04-calculus.tex:1018–1027`. -/
def tensor (j : Fin q → Fin e) (κ : I → ComplexSpace e → ℂ) (h : ℕ) (color : Fin h → Fin q) :
    I → ComplexSpace e → ℂ := fun i x => (1 / (h.factorial : ℂ)) * wirtJet j (List.ofFn color) (κ i) x

theorem Tube.wirt {u : I → ComplexSpace e → ℂ} (h : S.Tube u) (r : Fin q) : S.Tube fun i => wirt (j r) (u i) := by
  refine ⟨h.1.wirt S.stages.segments (j r), fun l => ?_⟩
  obtain ⟨t, smooth⟩ := h.1.smooth
  exact ((h.2 l).wirt S.stages.segments (j r)).congr S.stages.segments (smooth.mono fun p hp => (wirtBar_wirt hp (j l) (j r)).symm)

theorem Tube.wirtJet {u : I → ComplexSpace e → ℂ} (h : S.Tube u) (w : List (Fin q)) :
    S.Tube fun i => wirtJet j w (u i) := by
  induction w with
  | nil => exact h
  | cons r w ih => exact ih.wirt S r

/-- The Taylor sum of one child at the inner sheet. Source: `04-calculus.tex:1009–1031`. -/
theorem child_taylor {κ : I → ComplexSpace e → ℂ} (h : S.Tube κ) (K : ℕ) :
    readOn S.inner κ - ∑ h ∈ Finset.range K, ∑ color : Fin h → Fin q,
      readOn S.outer (tensor j κ h color) * ∏ s, S.step (color s) ∈ S.ring.order (K * S.gain) := by
  obtain ⟨t, tame⟩ := h.1
  choose t' holo using h.2
  let l := t ⊔ Finset.univ.sup t'
  have le (r : Fin q) : t' r ≤ l := (Finset.le_sup (Finset.mem_univ r)).trans le_sup_right
  refine ⟨l, fun N => (segment_taylor (S.stages.large l) j κ S.outer S.step S.gain_pos.le
    (fun N => Order.later S.stages.segments le_sup_left (tame N)) (fun r N M => Order.later S.stages.segments (le r) (holo r N M))
    (S.stages.first S.outer_smooth l) (fun c s N => Order.later S.stages bot_le (S.outer_tame c s N))
    (fun r N => Order.later S.stages bot_le (S.step_small r N)) K N).congr
      (Eventually.of_forall fun i => Eventually.of_forall fun y => ?_)⟩
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, readOn, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, tensor, inner, Finset.mul_sum, mul_assoc]

theorem tensor_order {κ : I → ComplexSpace e → ℂ} (h : S.Tube κ) (n : ℕ) (color : Fin n → Fin q) :
    readOn S.outer (tensor j κ n color) ∈ S.ring.order 0 :=
  ((h.wirtJet S (List.ofFn color)).read S).smul S.stages _

/-- The transition of a function at the inner sheet, up to every order, with children on the segments.
Source: `04-calculus.tex:101–109,1012–1017`. -/
def Transition (T : Set ℝ) (fin : ∀ M : ℝ, (T ∩ Iic M).Finite) (f : I → ComplexSpace e → ℂ)
    (κ : ℝ → I → ComplexSpace e → ℂ) : Prop :=
  ∀ B, Order H Λ (fun i => S.inner i (X i)) B
    fun i x => f i x - ∑ a ∈ below fin B, Complex.exp (-(a : ℂ) * S.rate i x) * κ a i x

/-- The Taylor sum of a function at the inner sheet. Source: `04-calculus.tex:1012–1031,1086–1093`. -/
theorem function_taylor {T : Set ℝ} {fin : ∀ M : ℝ, (T ∩ Iic M).Finite} {f : I → ComplexSpace e → ℂ}
    {κ : ℝ → I → ComplexSpace e → ℂ} (transition : S.Transition T fin f κ) (tube : ∀ a ∈ T, S.Tube (κ a)) (B : ℝ) (K : ℕ)
    (enough : ∀ a ∈ below fin B, B ≤ a + K * S.gain) :
    readOn S.inner f - S.ring.taylorSum (fun a h color => readOn S.outer (tensor j (κ a) h color)) (fun _ _ => True)
      (below fin B) K S.step ∈ S.ring.order B := by
  have first : readOn S.inner f - ∑ a ∈ below fin B, S.ring.symbol a * readOn S.inner (κ a) ∈ S.ring.order B := by
    refine (S.read_inner (transition B)).same fun i y => ?_
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply]
    rfl
  have second : ∑ a ∈ below fin B, S.ring.symbol a * (readOn S.inner (κ a) - ∑ h ∈ Finset.range K,
      ∑ color : Fin h → Fin q, readOn S.outer (tensor j (κ a) h color) * ∏ s, S.step (color s)) ∈ S.ring.order B :=
    (S.ring.order B).sum_mem fun a ha => S.ring.anti (enough a ha)
      (S.ring.mul_mem (S.ring.symbol_mem a) (S.child_taylor (tube a ((mem_below fin).mp ha).1) K))
  have := (S.ring.order B).add_mem first second
  convert this using 1
  simp only [ScaleRing.taylorSum, ite_true, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-! ### The correction -/

variable (seeds : PositiveImplicitSeeds 1)

/-- The exponents of the equations: zero and the seeds. -/
def seedValues : Set ℝ := {a | a = 0 ∨ owningExponent a ∈ seeds.support}

theorem seedValues_finite (M : ℝ) : (seedValues seeds ∩ Iic M).Finite := by
  refine ((seeds.prefixLeftFinite.1 M).union (Set.finite_singleton 0)).subset fun a ha => ?_
  rcases ha.1 with h | h
  · exact Or.inr h
  · exact Or.inl ⟨⟨_, h, rfl⟩, ha.2⟩

/-- The atoms of the recursion as functions on the old chart. Source: `04-calculus.tex:1018–1049`. -/
def atoms (j : Fin q → Fin e) (κ : Fin q → ℝ → I → ComplexSpace e → ℂ) (ι : Fin q → Fin q → I → ComplexSpace e → ℂ) :
    OwningTaylorAtom q → I → ComplexSpace e → ℂ
  | .inverse r l => ι r l
  | .tensor a h color r => if a = 0 ∧ h = 0 then 0 else tensor j (κ r a) h color

/-- The coefficient of the correction, a finite formula on the old chart. Source: `04-calculus.tex:1033–1049`. -/
def correction (j : Fin q → Fin e) (κ : Fin q → ℝ → I → ComplexSpace e → ℂ)
    (ι : Fin q → Fin q → I → ComplexSpace e → ℂ) (g : ℝ) (r : Fin q) : I → ComplexSpace e → ℂ :=
  MvPolynomial.eval₂ (constantFn I e) (atoms j κ ι) (owningCoefficientPolynomial seeds (owningExponent g) r)

/-- The equations of the two sheets. Source: `04-calculus.tex:968–977,1012–1027`. -/
structure Equations (κ : Fin q → ℝ → I → ComplexSpace e → ℂ) (ι : Fin q → Fin q → I → ComplexSpace e → ℂ) : Prop where
  low : ∀ g ∈ closureValues seeds, S.gain ≤ g
  tube : ∀ r, ∀ a, S.Tube (κ r a)
  inverse_tube : ∀ r l, S.Tube (ι r l)
  transition : ∃ K : Fin q → I → ComplexSpace e → ℂ,
    (∀ r, S.Transition (seedValues seeds) (seedValues_finite seeds) (K r) (κ r)) ∧
      ∀ᶠ i in H ⊥, ∀ r, ∀ᶠ y in 𝓝 (X i), K r i (S.inner i y) = 0
  outer_zero : ∀ᶠ i in H ⊥, ∀ r, ∀ᶠ y in 𝓝 (X i), κ r 0 i (S.outer i y) = 0
  inverse : ∃ t, ∀ᶠ i in H t, ∀ r l, ∀ᶠ y in 𝓝 (X i),
    ∑ s, ι r s i (S.outer i y) * wirt (j l) (κ s 0 i) (S.outer i y) = if r = l then 1 else 0

theorem order_of_zero {u : I → ComplexSpace d → ℂ} {t : T} (h : ∀ᶠ i in H t, ∀ᶠ y in 𝓝 (X i), u i y = 0) (B : ℝ) :
    u ∈ S.ring.order B := (Order.zero B).congr S.stages (h.mono fun _ hi => hi.mono fun _ hy => hy.symm)

variable {seeds} {κ : Fin q → ℝ → I → ComplexSpace e → ℂ} {ι : Fin q → Fin q → I → ComplexSpace e → ℂ}

theorem Equations.atom_order (E : S.Equations seeds κ ι) (t : OwningTaylorAtom q) :
    readOn S.outer (atoms j κ ι t) ∈ S.ring.order 0 := by
  cases t with
  | inverse r l => exact (E.inverse_tube r l).read S
  | tensor a h color r =>
    by_cases z : a = 0 ∧ h = 0
    · simp only [atoms, ite_eq_left z, map_zero]
      exact (S.ring.order 0).zero_mem
    · simp only [atoms, ite_eq_right z]
      exact S.tensor_order (E.tube r a) h color

theorem read_correction (seeds : PositiveImplicitSeeds 1) (g : ℝ) (r : Fin q) :
    readOn S.outer (correction seeds j κ ι g r) = MvPolynomial.eval₂ S.ring.scalar (fun t => readOn S.outer (atoms j κ ι t))
      (owningCoefficientPolynomial seeds (owningExponent g) r) :=
  MvPolynomial.hom_eval₂ _ _ _ _

/-- The difference of the two sheets has the coefficients of the formal implicit recursion.
Source: `04-calculus.tex:1018–1084`. -/
theorem Equations.correction_series (E : S.Equations seeds κ ι) (B : ℝ) (r : Fin q) :
    S.step r - ∑ g ∈ below (closureValues_finite seeds) B, S.ring.symbol g * readOn S.outer (correction seeds j κ ι g r) ∈
      S.ring.order B := by
  simp only [S.read_correction]
  refine S.ring.implicit_series seeds _ (E.atom_order S) (fun color r => ?_) (fun B r l => ?_) S.step S.gain_pos E.low
    (fun r => .first fun N => S.step_small r N) (fun B => ?_) B r
  · simp only [atoms, and_self, ite_true, map_zero]
  · obtain ⟨t, inverse⟩ := E.inverse
    refine S.order_of_zero (t := t) ?_ B
    filter_upwards [inverse] with i h
    filter_upwards [h r l] with y hy
    have one (s : Fin q) : readOn S.outer (atoms j κ ι (.tensor 0 1 (fun _ => l) s)) i y =
        wirt (j l) (κ s 0 i) (S.outer i y) := by
      simp [atoms, readOn, tensor, wirtJet]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, one]
    refine sub_eq_zero.mpr (hy.trans ?_)
    split_ifs <;> rfl
  · have positive (a : ℝ) (ha : a ∈ seedValues seeds) : 0 ≤ a := by
      rcases ha with h | h
      · exact h.ge
      · by_contra neg
        have pos := seeds.positive _ h
        have : (0 : ℝ) < a := (Prod.Lex.toLex_lt_toLex.mp pos).elim id fun h => (lt_irrefl _ h.2).elim
        exact neg this.le
    -- the terms below a positive budget
    let B' := max B 1
    have B1 : B ≤ B' := le_max_left _ _
    obtain ⟨K, hK⟩ := exists_nat_ge (max (B' / S.gain) 2)
    have big : B' ≤ K * S.gain := (div_le_iff₀ S.gain_pos).mp ((le_max_left _ _).trans hK)
    have two : 1 < K := by
      have : (2 : ℝ) ≤ K := (le_max_right _ _).trans hK
      exact_mod_cast lt_of_lt_of_le one_lt_two this
    have zero : 0 ∈ below (seedValues_finite seeds) B' :=
      (mem_below _).mpr ⟨Or.inl rfl, zero_lt_one.trans_le (le_max_right _ _)⟩
    refine ⟨below (seedValues_finite seeds) B', K, zero, two, B1.trans big, fun a ha => ((mem_below _).mp ha).1,
      fun a h lt => (mem_below _).mpr ⟨Or.inr h, lt.trans_le B1⟩, fun r => S.ring.anti B1 ?_⟩
    obtain ⟨eq, transition, vanish⟩ := E.transition
    have expansion := S.function_taylor (transition r) (fun a _ => E.tube r a) B' K fun a ha => by
      linarith [positive a ((mem_below _).mp ha).1]
    have left : readOn S.inner (eq r) ∈ S.ring.order B' := S.order_of_zero (vanish.mono fun i h => h r) B'
    have constant : readOn S.outer (κ r 0) ∈ S.ring.order B' := S.order_of_zero (E.outer_zero.mono fun i h => h r) B'
    have := (S.ring.order B').sub_mem ((S.ring.order B').sub_mem left expansion) constant
    convert this using 1
    rw [sub_sub_cancel]
    refine eq_sub_of_add_eq ?_
    simp only [ScaleRing.taylorSum, ite_true]
    rw [← Finset.add_sum_erase _ _ zero, ← Finset.add_sum_erase _ _ zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (zero_lt_one.trans two)),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (zero_lt_one.trans two))]
    have same (a : ℝ) (h : ℕ) (color : Fin h → Fin q) (ne : ¬(a = 0 ∧ h = 0)) :
        readOn S.outer (atoms j κ ι (.tensor a h color r)) = readOn S.outer (tensor j (κ r a) h color) := by
      simp only [atoms, ite_eq_right ne]
    have start : S.ring.symbol 0 * ∑ color : Fin 0 → Fin q, readOn S.outer (tensor j (κ r 0) 0 color) *
        ∏ t, S.step (color t) = readOn S.outer (κ r 0) := by
      rw [S.ring.symbol_zero, Fintype.sum_unique]
      funext i y
      simp [readOn, tensor, wirtJet]
    have none : S.ring.symbol 0 * ∑ color : Fin 0 → Fin q, readOn S.outer (atoms j κ ι (.tensor 0 0 color r)) *
        ∏ t, S.step (color t) = 0 := by
      rw [Finset.sum_eq_zero fun color _ => by simp only [atoms, and_self, ite_true, map_zero, zero_mul], mul_zero]
    rw [start, none, zero_add]
    have e1 : ∑ h ∈ (Finset.range K).erase 0, S.ring.symbol 0 * ∑ color : Fin h → Fin q,
        readOn S.outer (atoms j κ ι (.tensor 0 h color r)) * ∏ t, S.step (color t) =
          ∑ h ∈ (Finset.range K).erase 0, S.ring.symbol 0 * ∑ color : Fin h → Fin q,
            readOn S.outer (tensor j (κ r 0) h color) * ∏ t, S.step (color t) :=
      Finset.sum_congr rfl fun h hh => by
        refine congrArg (S.ring.symbol 0 * ·) (Finset.sum_congr rfl fun color _ => ?_)
        rw [same 0 h color fun z => (Finset.mem_erase.mp hh).1 z.2]
    have e2 : ∑ a ∈ (below (seedValues_finite seeds) B').erase 0, ∑ h ∈ Finset.range K, S.ring.symbol a *
        ∑ color : Fin h → Fin q, readOn S.outer (atoms j κ ι (.tensor a h color r)) * ∏ t, S.step (color t) =
          ∑ a ∈ (below (seedValues_finite seeds) B').erase 0, ∑ h ∈ Finset.range K, S.ring.symbol a *
            ∑ color : Fin h → Fin q, readOn S.outer (tensor j (κ r a) h color) * ∏ t, S.step (color t) :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun h _ => by
        refine congrArg (S.ring.symbol a * ·) (Finset.sum_congr rfl fun color _ => ?_)
        rw [same a h color fun z => (Finset.mem_erase.mp ha).1 z.1]
    rw [e1, e2]
    ring

/-- The re-expanded coefficient of a function, a finite formula on the old chart. The collisions `fib g` are those of
total exponent `g`. Source: `04-calculus.tex:1086–1093`. -/
def reexpanded (seeds : PositiveImplicitSeeds 1) (j : Fin q → Fin e) (κ : Fin q → ℝ → I → ComplexSpace e → ℂ)
    (ι : Fin q → Fin q → I → ComplexSpace e → ℂ) (child : ℝ → I → ComplexSpace e → ℂ) (fib : ℝ → Finset Collision)
    (g : ℝ) : I → ComplexSpace e → ℂ :=
  ∑ p ∈ fib g, ScaleRing.collisionWeight (fun a h color => tensor j (child a) h color) (correction seeds j κ ι) p

/-- A function with a differentiated transition at the inner sheet has there the transition with its re-expanded
coefficients, read on the outer sheet. Source: `04-calculus.tex:1086–1093`. -/
theorem Equations.function_series (E : S.Equations seeds κ ι) {T : Set ℝ} {finT : ∀ M : ℝ, (T ∩ Iic M).Finite}
    {f : I → ComplexSpace e → ℂ} {child : ℝ → I → ComplexSpace e → ℂ} (transition : S.Transition T finT f child)
    (tube : ∀ a, S.Tube (child a)) (fib : ℝ → Finset Collision)
    (mem_fib : ∀ g p, p ∈ fib g ↔ (ofLex p.1).1 ∈ T ∧ (∀ a ∈ p.2, a ∈ implicitPositiveClosure seeds) ∧ p.total = g)
    {V : Set ℝ} (finV : ∀ M : ℝ, (V ∩ Iic M).Finite) (inV : ∀ g p, p ∈ fib g → g ∈ V) (B : ℝ) :
    readOn S.inner f - ∑ g ∈ below finV B, S.ring.symbol g * readOn S.outer (reexpanded seeds j κ ι child fib g) ∈
      S.ring.order B := by
  have order (g : ℝ) (r : Fin q) : readOn S.outer (correction seeds j κ ι g r) ∈ S.ring.order 0 := by
    rw [S.read_correction]
    exact S.ring.eval_mem (E.atom_order S) _
  have key := S.ring.substitution_series seeds (fun g r => readOn S.outer (correction seeds j κ ι g r)) order S.step
    S.gain_pos E.low (fun r => .first fun N => S.step_small r N) (fun B r => E.correction_series S B r)
    (fun a h color => readOn S.outer (tensor j (child a) h color)) (fun a h color => S.tensor_order (tube a) h color)
    T finT fib mem_fib V finV inV (readOn S.inner f) (fun B => ?_) B
  · convert key using 1
    refine congrArg (readOn S.inner f - ·) (Finset.sum_congr rfl fun g _ => congrArg (S.ring.symbol g * ·) ?_)
    simp only [reexpanded, ScaleRing.collisionWeight, map_sum, map_mul, map_prod]
  · obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ a ∈ below finT B, B - a ≤ L := by
      classical
      obtain ⟨L, h⟩ := ((below finT B).image fun a => B - a).finite_toSet.bddAbove
      exact ⟨L, fun a ha => h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))⟩
    obtain ⟨K, hK⟩ := exists_nat_ge (max L B / S.gain)
    have big : max L B ≤ K * S.gain := (div_le_iff₀ S.gain_pos).mp hK
    have enough (a : ℝ) (ha : a ∈ below finT B) : B ≤ a + K * S.gain := by
      linarith [hL a ha, le_max_left L B]
    exact ⟨below finT B, K, fun a ha => ((mem_below finT).mp ha).1, fun a h lt => (mem_below finT).mpr ⟨h, lt⟩, enough,
      (le_max_right _ _).trans big, S.function_taylor transition (fun a _ => tube a) B K enough⟩

#print axioms Equations.correction_series
#print axioms Equations.function_series

end SheetPair

end Hilbert16.CleanRoom.Series
