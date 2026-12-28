import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.Clearing.AnalyticQuotientData
import Hilbert16.Blueprint.Matching.Clearing.ClearedAnalyticGraphSystem
import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.Clearing.DerivativeOrder
import Hilbert16.Blueprint.Matching.Clearing.LiftedGeneratorJets
import Hilbert16.Blueprint.Matching.ExpressionRegularity
import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
/-!
# Finite analytic clearing of differential expressions

Each old independent derivative is represented by its supplied analytic
quotient. The finite expression compiler applies the ordinary product and
quotient rules before replacing each resulting equation by its numerator.
-/

noncomputable section

namespace Hilbert16.DifferentialClearing

open Set Filter
open scoped Topology

namespace RationalExpression

open Hilbert16.Blueprint
open Hilbert16.Blueprint.OpenSystem

variable {a n m extra : ℕ} {S : OpenSystem a n m}

/-- Rational expressions in old coordinates and old independent jets. -/
inductive Expr (S : OpenSystem a n m) (extra : ℕ) where
  | constant (c : ℝ)
  | coordinate (j : Fin (a + n + extra))
  | equation (j : Fin m) (word : List (Fin (a + n + extra)))
  | margin (j : Fin S.marginCount) (word : List (Fin (a + n + extra)))
  | add (f g : Expr S extra)
  | mul (f g : Expr S extra)
  | inv (f : Expr S extra)
deriving Inhabited

def eval {S : OpenSystem a n m} {extra : ℕ} :
    Expr S extra → Space (a + n + extra) → ℝ
  | .constant c => fun _ => c
  | .coordinate j => fun x => x j
  | .equation j word => independentJet word (fun y => S.equation (S.original extra y) j)
  | .margin j word => independentJet word (fun y => S.margin j (S.original extra y))
  | .add f g => fun x => eval f x + eval g x
  | .mul f g => fun x => eval f x * eval g x
  | .inv f => fun x => (eval f x)⁻¹

namespace Expr

def eval {S : OpenSystem a n m} {extra : ℕ} :
    Expr S extra → Space (a + n + extra) → ℝ := RationalExpression.eval

end Expr

def jetOrder {S : OpenSystem a n m} {extra : ℕ} : Expr S extra → ℕ
  | .constant _ | .coordinate _ => 0
  | .equation _ word | .margin _ word => word.length
  | .add f g | .mul f g => max (jetOrder f) (jetOrder g)
  | .inv f => jetOrder f

/-- Formal independent differentiation, with one additional old jet word. -/
def derivative {S : OpenSystem a n m} {extra : ℕ}
    (j : Fin (a + n + extra)) : Expr S extra → Expr S extra
  | .constant _ => .constant 0
  | .coordinate i => .constant (if i = j then 1 else 0)
  | .equation i word => .equation i (j :: word)
  | .margin i word => .margin i (j :: word)
  | .add f g => .add (derivative j f) (derivative j g)
  | .mul f g => .add (.mul (derivative j f) g) (.mul f (derivative j g))
  | .inv f => .mul (.constant (-1))
      (.mul (derivative j f) (.inv (.mul f f)))

def compile {S : OpenSystem a n m} {extra : ℕ} :
    OpenSystem.Expression S extra → Expr S extra
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .equation j => .equation j []
  | .margin j => .margin j []
  | .add f g => .add (compile f) (compile g)
  | .mul f g => .mul (compile f) (compile g)
  | .inv f => .inv (compile f)
  | .differentiate j f => derivative j (compile f)

def RegularAt {S : OpenSystem a n m} {extra : ℕ} :
    Expr S extra → Space (a + n + extra) → Prop
  | .constant _ => fun _ => True
  | .coordinate _ => fun _ => True
  | .equation _ _ => fun _ => True
  | .margin _ _ => fun _ => True
  | .add f g => fun x => RegularAt f x ∧ RegularAt g x
  | .mul f g => fun x => RegularAt f x ∧ RegularAt g x
  | .inv f => fun x => RegularAt f x ∧ eval f x ≠ 0

namespace Expr

def jetOrder {S : OpenSystem a n m} {extra : ℕ} : Expr S extra → ℕ :=
  RationalExpression.jetOrder

def RegularAt {S : OpenSystem a n m} {extra : ℕ} :
    Expr S extra → Space (a + n + extra) → Prop := RationalExpression.RegularAt

end Expr

theorem derivative_regular {S : OpenSystem a n m} {extra : ℕ}
    (j : Fin (a + n + extra)) (f : Expr S extra) (x : Space (a + n + extra))
    (hf : RegularAt f x) : RegularAt (derivative j f) x := by
  induction f with
  | constant c => trivial
  | coordinate i => trivial
  | equation i word => trivial
  | margin i word => trivial
  | add f g hf' hg' => exact ⟨hf' hf.1, hg' hf.2⟩
  | mul f g hf' hg' =>
      exact ⟨⟨hf' hf.1, hf.2⟩, ⟨hf.1, hg' hf.2⟩⟩
  | inv f ih =>
      change True ∧ (RegularAt (derivative j f) x ∧
        (RegularAt (.mul f f) x ∧ eval (.mul f f) x ≠ 0))
      refine ⟨trivial, ih hf.1, ⟨hf.1, hf.1⟩, ?_⟩
      simpa [eval] using mul_ne_zero hf.2 hf.2

theorem independentJet_analyticAt {N : ℕ} (word : List (Fin N))
    (f : Space N → ℝ) {x : Space N} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (independentJet word f) x := by
  induction word with
  | nil => simpa [independentJet] using hf
  | cons j rest ih =>
      change AnalyticAt ℝ
        (fun y => fderiv ℝ (independentJet rest f) y (Pi.single j 1)) x
      have hd : AnalyticAt ℝ (fun y => fderiv ℝ (independentJet rest f) y) x := ih.fderiv
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).analyticAt _).comp hd

theorem baseEquation_analyticAt {S : OpenSystem a n m} {extra : ℕ}
    (j : Fin m) (x : Space (a + n + extra)) (hx : S.original extra x ∈ S.domain) :
    AnalyticAt ℝ (fun y => S.equation (S.original extra y) j) x := by
  have horig : AnalyticAt ℝ (S.original extra) x := by
    apply analyticAt_pi_iff.mpr
    intro i
    exact (ContinuousLinearMap.proj (Fin.castAdd extra i) :
      Space (a + n + extra) →L[ℝ] ℝ).analyticAt x
  exact ((ContinuousLinearMap.proj j : Space m →L[ℝ] ℝ).analyticAt _).comp
    ((S.equation_analytic (S.original extra x) hx).comp horig)

theorem baseMargin_analyticAt {S : OpenSystem a n m} {extra : ℕ}
    (j : Fin S.marginCount) (x : Space (a + n + extra))
    (hx : S.original extra x ∈ S.domain) :
    AnalyticAt ℝ (fun y => S.margin j (S.original extra y)) x := by
  have horig : AnalyticAt ℝ (S.original extra) x := by
    apply analyticAt_pi_iff.mpr
    intro i
    exact (ContinuousLinearMap.proj (Fin.castAdd extra i) :
      Space (a + n + extra) →L[ℝ] ℝ).analyticAt x
  exact (S.margin_analytic j (S.original extra x) hx).comp horig

theorem analyticAt_eval {S : OpenSystem a n m} {extra : ℕ}
    (r : Expr S extra) (x : Space (a + n + extra))
    (hx : S.original extra x ∈ S.domain) (hr : RegularAt r x) :
    AnalyticAt ℝ r.eval x := by
  induction r generalizing x with
  | constant c => exact analyticAt_const
  | coordinate j =>
      exact (ContinuousLinearMap.proj j : Space (a + n + extra) →L[ℝ] ℝ).analyticAt x
  | equation j word =>
      exact independentJet_analyticAt word _ (baseEquation_analyticAt j x hx)
  | margin j word =>
      exact independentJet_analyticAt word _ (baseMargin_analyticAt j x hx)
  | add f g hf hg => exact (hf x hx hr.1).add (hg x hx hr.2)
  | mul f g hf hg => exact (hf x hx hr.1).mul (hg x hx hr.2)
  | inv f hf => exact (hf x hx hr.1).inv hr.2

theorem eval_derivative {S : OpenSystem a n m} {extra : ℕ}
    (j : Fin (a + n + extra)) (r : Expr S extra) (x : Space (a + n + extra))
    (hx : S.original extra x ∈ S.domain) (hr : RegularAt r x) :
    (derivative j r).eval x = fderiv ℝ r.eval x (Pi.single j 1) := by
  induction r with
  | constant c => simp [derivative, Expr.eval, eval]
  | coordinate i =>
      let P : Space (a + n + extra) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (a + n + extra) => ℝ) i
      have hproj : HasFDerivAt (fun y : Space (a + n + extra) => y i) P x := by
        change HasFDerivAt (fun y : Fin (a + n + extra) → ℝ => y i) P x
        exact P.hasFDerivAt
      change (if i = j then 1 else 0) =
        fderiv ℝ (fun y : Space (a + n + extra) => y i) x (Pi.single j 1)
      rw [hproj.fderiv]
      simp [P, ContinuousLinearMap.proj_apply, Pi.single_apply]
  | equation i word => rfl
  | margin i word => rfl
  | add f g hf hg =>
      have hdf := (analyticAt_eval f x hx hr.1).differentiableAt
      have hdg := (analyticAt_eval g x hx hr.2).differentiableAt
      change eval (derivative j (.add f g)) x =
        fderiv ℝ (fun y => eval f y + eval g y) x (Pi.single j 1)
      have hadd : fderiv ℝ (fun y => eval f y + eval g y) x =
          fderiv ℝ (eval f) x + fderiv ℝ (eval g) x := by
        exact fderiv_fun_add hdf hdg
      rw [hadd]
      simp only [derivative, eval, ContinuousLinearMap.add_apply]
      have hdfval : eval (derivative j f) x =
          fderiv ℝ (eval f) x (Pi.single j 1) := by simpa only [Expr.eval] using hf hr.1
      have hdgval : eval (derivative j g) x =
          fderiv ℝ (eval g) x (Pi.single j 1) := by simpa only [Expr.eval] using hg hr.2
      rw [hdfval, hdgval]
  | mul f g hf hg =>
      have hdf := (analyticAt_eval f x hx hr.1).differentiableAt
      have hdg := (analyticAt_eval g x hx hr.2).differentiableAt
      change eval (derivative j (.mul f g)) x =
        fderiv ℝ (fun y => eval f y * eval g y) x (Pi.single j 1)
      have hmul : fderiv ℝ (fun y => eval f y * eval g y) x =
          eval f x • fderiv ℝ (eval g) x + eval g x • fderiv ℝ (eval f) x := by
        exact fderiv_fun_mul hdf hdg
      rw [hmul]
      simp only [derivative, eval, ContinuousLinearMap.add_apply,
        smul_eq_mul]
      have hdfval : eval (derivative j f) x =
          fderiv ℝ (eval f) x (Pi.single j 1) := by simpa only [Expr.eval] using hf hr.1
      have hdgval : eval (derivative j g) x =
          fderiv ℝ (eval g) x (Pi.single j 1) := by simpa only [Expr.eval] using hg hr.2
      rw [hdfval, hdgval]
      simp only [smul_apply, smul_eq_mul]
      ring
  | inv f hf =>
      have hdf := (analyticAt_eval f x hx hr.1).differentiableAt
      change eval (derivative j (.inv f)) x =
        fderiv ℝ ((fun t : ℝ => t⁻¹) ∘ eval f) x (Pi.single j 1)
      rw [fderiv_comp (f := eval f) (g := fun t : ℝ => t⁻¹)
        (hg := differentiableAt_inv (𝕜 := ℝ) hr.2) (hf := hdf)]
      rw [fderiv_inv' hr.2]
      simp only [derivative, eval, ContinuousLinearMap.comp_apply]
      have hdfval : eval (derivative j f) x =
          fderiv ℝ (eval f) x (Pi.single j 1) := by simpa only [Expr.eval] using hf hr.1
      rw [hdfval]
      simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply]
      field_simp [hr.2]

theorem compile_spec {S : OpenSystem a n m} {extra : ℕ}
    (e : OpenSystem.Expression S extra) (x : Space (a + n + extra))
    (hx : S.original extra x ∈ S.domain) (he : e.RegularAt x) :
    RegularAt (compile e) x ∧ (compile e).eval x = e.eval x := by
  induction e generalizing x with
  | constant c => exact ⟨trivial, rfl⟩
  | coordinate j => exact ⟨trivial, rfl⟩
  | equation j => exact ⟨trivial, rfl⟩
  | margin j => exact ⟨trivial, rfl⟩
  | add f g hf hg =>
      rcases hf x hx he.1 with ⟨hregf, hvalf⟩
      rcases hg x hx he.2 with ⟨hregg, hvalg⟩
      refine ⟨⟨hregf, hregg⟩, ?_⟩
      change (compile f).eval x + (compile g).eval x = f.eval x + g.eval x
      rw [hvalf, hvalg]
  | mul f g hf hg =>
      rcases hf x hx he.1 with ⟨hregf, hvalf⟩
      rcases hg x hx he.2 with ⟨hregg, hvalg⟩
      refine ⟨⟨hregf, hregg⟩, ?_⟩
      change (compile f).eval x * (compile g).eval x = f.eval x * g.eval x
      rw [hvalf, hvalg]
  | inv f hf =>
      rcases hf x hx he.1 with ⟨hreg, hval⟩
      refine ⟨⟨hreg, ?_⟩, ?_⟩
      · intro hzero
        apply he.2
        rw [← hval]
        exact hzero
      · change ((compile f).eval x)⁻¹ = (f.eval x)⁻¹
        rw [hval]
  | differentiate j f hf =>
      have hsub := hf x hx he
      have hnear : (compile f).eval =ᶠ[𝓝 x] f.eval := by
        filter_upwards [f.eventually_regular x hx he] with y hy
        exact (hf y hy.1 hy.2).2
      refine ⟨derivative_regular j (compile f) x hsub.1, ?_⟩
      change (derivative j (compile f)).eval x =
        fderiv ℝ f.eval x (Pi.single j 1)
      calc
        (derivative j (compile f)).eval x =
            fderiv ℝ (compile f).eval x (Pi.single j 1) :=
          eval_derivative j (compile f) x hx hsub.1
        _ = fderiv ℝ f.eval x (Pi.single j 1) := by rw [hnear.fderiv_eq]

theorem compile_regular {S : OpenSystem a n m} {extra : ℕ}
    (e : OpenSystem.Expression S extra) (x : Space (a + n + extra))
    (hx : S.original extra x ∈ S.domain) (he : e.RegularAt x) :
    RegularAt (compile e) x := (compile_spec e x hx he).1

theorem compile_eval {S : OpenSystem a n m} {extra : ℕ}
    (e : OpenSystem.Expression S extra) (x : Space (a + n + extra))
    (hx : S.original extra x ∈ S.domain) (he : e.RegularAt x) :
    (compile e).eval x = e.eval x := (compile_spec e x hx he).2

theorem derivative_jetOrder_le {S : OpenSystem a n m} {extra : ℕ}
    (j : Fin (a + n + extra)) (f : Expr S extra) :
    jetOrder (derivative j f) ≤ jetOrder f + 1 := by
  induction f with
  | constant c => simp [derivative, jetOrder]
  | coordinate i => simp [derivative, jetOrder]
  | equation i word => simp [derivative, jetOrder]
  | margin i word => simp [derivative, jetOrder]
  | add f g hf hg =>
      simp only [derivative, jetOrder]
      apply Nat.max_le.mpr
      constructor
      · exact le_trans hf (Nat.add_le_add_right (le_max_left _ _) 1)
      · exact le_trans hg (Nat.add_le_add_right (le_max_right _ _) 1)
  | mul f g hf hg =>
      simp only [derivative, jetOrder]
      apply Nat.max_le.mpr
      constructor
      · apply Nat.max_le.mpr
        constructor
        · exact le_trans hf (Nat.add_le_add_right (le_max_left _ _) 1)
        · exact le_trans (Nat.le_refl _) (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
      · apply Nat.max_le.mpr
        constructor
        · exact le_trans (Nat.le_refl _) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
        · exact le_trans hg (Nat.add_le_add_right (le_max_right _ _) 1)
  | inv f hf =>
      simp only [derivative, jetOrder]
      apply Nat.max_le.mpr
      constructor
      · exact Nat.zero_le _
      · apply Nat.max_le.mpr
        constructor
        · exact hf
        · simpa [Nat.max_self] using (Nat.le_succ (jetOrder f))

theorem compile_jetOrder_le {S : OpenSystem a n m} {extra : ℕ}
    (e : OpenSystem.Expression S extra) :
    jetOrder (compile e) ≤ OpenSystem.Expression.derivativeOrder e := by
  induction e with
  | constant c => simp [compile, jetOrder, OpenSystem.Expression.derivativeOrder]
  | coordinate j => simp [compile, jetOrder, OpenSystem.Expression.derivativeOrder]
  | equation j => simp [compile, jetOrder, OpenSystem.Expression.derivativeOrder]
  | margin j => simp [compile, jetOrder, OpenSystem.Expression.derivativeOrder]
  | add f g hf hg =>
      simp only [compile, jetOrder, OpenSystem.Expression.derivativeOrder]
      exact max_le_max hf hg
  | mul f g hf hg =>
      simp only [compile, jetOrder, OpenSystem.Expression.derivativeOrder]
      exact max_le_max hf hg
  | inv f hf => exact hf
  | differentiate j f hf =>
      exact (derivative_jetOrder_le j (compile f)).trans
        (Nat.add_le_add_right hf 1)

theorem mem_le_foldr_max (values : List ℕ) {v : ℕ} (hv : v ∈ values) :
    v ≤ values.foldr max 0 := by
  induction values with
  | nil => simp at hv
  | cons a rest ih =>
      simp only [List.mem_cons, List.foldr_cons] at hv ⊢
      rcases hv with rfl | hv
      · exact le_max_left _ _
      · exact le_trans (ih hv) (le_max_right _ _)

theorem derivativeOrder_le_demandOrder {S : OpenSystem a n m} {extra : ℕ}
    (G : OpenSystem.Generated S extra) (e : OpenSystem.Expression S extra)
    (he : e ∈ G.equations ++ G.margins) :
    OpenSystem.Expression.derivativeOrder e ≤ G.demandOrder := by
  apply mem_le_foldr_max
  apply List.mem_map.mpr
  exact ⟨e, he, rfl⟩

end RationalExpression

open Hilbert16.Blueprint
open RationalExpression

/-- Lift a rational differential expression to analytic numerator and
denominator functions on the enlarged ambient space. -/
noncomputable def liftedQuotient {a n m extra k : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (H : RegularGraph (a + n + extra) k)
    (b : Space ((a + n + extra) + k)) (P : LiftedGeneratorJets G H b)
    (r : RationalExpression.Expr S extra) (hr : r.jetOrder ≤ G.demandOrder) :
    AnalyticQuotientData b :=
  match r with
  | .constant c =>
      ⟨(fun _ => c), (fun _ => 1), analyticAt_const, analyticAt_const⟩
  | .coordinate j =>
      ⟨(fun z => z (Fin.castAdd k j)), (fun _ => 1),
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin ((a + n + extra) + k) => ℝ) (Fin.castAdd k j)).analyticAt b,
        analyticAt_const⟩
  | .equation j word =>
      P.equationJet j word (by
        change word.length ≤ G.demandOrder at hr
        exact hr)
  | .margin j word =>
      P.marginJet j word (by
        change word.length ≤ G.demandOrder at hr
        exact hr)
  | .add f g =>
      let horderf : f.jetOrder ≤ G.demandOrder := by
        change max f.jetOrder g.jetOrder ≤ G.demandOrder at hr
        exact (le_max_left _ _).trans hr
      let horderg : g.jetOrder ≤ G.demandOrder := by
        change max f.jetOrder g.jetOrder ≤ G.demandOrder at hr
        exact (le_max_right _ _).trans hr
      let qf := liftedQuotient G H b P f horderf
      let qg := liftedQuotient G H b P g horderg
      ⟨(fun z => qf.numerator z * qg.denominator z +
          qg.numerator z * qf.denominator z),
        (fun z => qf.denominator z * qg.denominator z),
        (qf.numerator_analytic.mul qg.denominator_analytic).add
          (qg.numerator_analytic.mul qf.denominator_analytic),
        qf.denominator_analytic.mul qg.denominator_analytic⟩
  | .mul f g =>
      let horderf : f.jetOrder ≤ G.demandOrder := by
        change max f.jetOrder g.jetOrder ≤ G.demandOrder at hr
        exact (le_max_left _ _).trans hr
      let horderg : g.jetOrder ≤ G.demandOrder := by
        change max f.jetOrder g.jetOrder ≤ G.demandOrder at hr
        exact (le_max_right _ _).trans hr
      let qf := liftedQuotient G H b P f horderf
      let qg := liftedQuotient G H b P g horderg
      ⟨(fun z => qf.numerator z * qg.numerator z),
        (fun z => qf.denominator z * qg.denominator z),
        qf.numerator_analytic.mul qg.numerator_analytic,
        qf.denominator_analytic.mul qg.denominator_analytic⟩
  | .inv f =>
      let horderf : f.jetOrder ≤ G.demandOrder := by
        change f.jetOrder ≤ G.demandOrder at hr
        exact hr
      let q := liftedQuotient G H b P f horderf
      ⟨q.denominator, q.numerator, q.denominator_analytic, q.numerator_analytic⟩
termination_by sizeOf r
decreasing_by all_goals simp_wf <;> omega

theorem liftedQuotient_correct {a n m extra k : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (H : RegularGraph (a + n + extra) k)
    (b : Space ((a + n + extra) + k)) (P : LiftedGeneratorJets G H b)
    (r : RationalExpression.Expr S extra) (hr : r.jetOrder ≤ G.demandOrder)
    (x : Space (a + n + extra)) (hx : x ∈ G.domain) (hxH : x ∈ H.base)
    (hz : Fin.append x (H.branch x) ∈ P.neighborhood) (hreg : r.RegularAt x) :
    let Q := liftedQuotient G H b P r hr
    Q.denominator (Fin.append x (H.branch x)) ≠ 0 ∧
      r.eval x = Q.numerator (Fin.append x (H.branch x)) /
        Q.denominator (Fin.append x (H.branch x)) := by
  induction r generalizing x with
  | constant c => simp [liftedQuotient, RationalExpression.eval, RationalExpression.Expr.eval]
  | coordinate j =>
      simp [liftedQuotient, RationalExpression.eval, RationalExpression.Expr.eval,
        Fin.append_left]
  | equation j word =>
      have hw : word.length ≤ G.demandOrder := by
        change word.length ≤ G.demandOrder at hr
        exact hr
      simpa [liftedQuotient, RationalExpression.eval, RationalExpression.Expr.eval] using
        P.equation_identity j word hw x hx hxH hz
  | margin j word =>
      have hw : word.length ≤ G.demandOrder := by
        change word.length ≤ G.demandOrder at hr
        exact hr
      simpa [liftedQuotient, RationalExpression.eval, RationalExpression.Expr.eval] using
        P.margin_identity j word hw x hx hxH hz
  | add f g ihf ihg =>
      simp only [liftedQuotient]
      have horderf : jetOrder f ≤ G.demandOrder := by
        change max (jetOrder f) (jetOrder g) ≤ G.demandOrder at hr
        exact (le_max_left _ _).trans hr
      have horderg : jetOrder g ≤ G.demandOrder := by
        change max (jetOrder f) (jetOrder g) ≤ G.demandOrder at hr
        exact (le_max_right _ _).trans hr
      have hf := ihf horderf x hx hxH hz hreg.1
      have hg := ihg horderg x hx hxH hz hreg.2
      have hqf : (liftedQuotient G H b P f horderf).denominator
          (Fin.append x (H.branch x)) ≠ 0 ∧
          f.eval x = (liftedQuotient G H b P f horderf).numerator
            (Fin.append x (H.branch x)) /
            (liftedQuotient G H b P f horderf).denominator
              (Fin.append x (H.branch x)) := by simpa using hf
      have hqg : (liftedQuotient G H b P g horderg).denominator
          (Fin.append x (H.branch x)) ≠ 0 ∧
          g.eval x = (liftedQuotient G H b P g horderg).numerator
            (Fin.append x (H.branch x)) /
            (liftedQuotient G H b P g horderg).denominator
              (Fin.append x (H.branch x)) := by simpa using hg
      change (liftedQuotient G H b P f horderf).denominator
          (Fin.append x (H.branch x)) *
        (liftedQuotient G H b P g horderg).denominator
          (Fin.append x (H.branch x)) ≠ 0 ∧
        f.eval x + g.eval x =
          ((liftedQuotient G H b P f horderf).numerator
              (Fin.append x (H.branch x)) *
            (liftedQuotient G H b P g horderg).denominator
              (Fin.append x (H.branch x)) +
            (liftedQuotient G H b P g horderg).numerator
              (Fin.append x (H.branch x)) *
            (liftedQuotient G H b P f horderf).denominator
              (Fin.append x (H.branch x))) /
          ((liftedQuotient G H b P f horderf).denominator
              (Fin.append x (H.branch x)) *
            (liftedQuotient G H b P g horderg).denominator
              (Fin.append x (H.branch x)))
      refine ⟨mul_ne_zero hqf.1 hqg.1, ?_⟩
      rw [hqf.2, hqg.2]
      field_simp [hqf.1, hqg.1]
  | mul f g ihf ihg =>
      simp only [liftedQuotient]
      have horderf : jetOrder f ≤ G.demandOrder := by
        change max (jetOrder f) (jetOrder g) ≤ G.demandOrder at hr
        exact (le_max_left _ _).trans hr
      have horderg : jetOrder g ≤ G.demandOrder := by
        change max (jetOrder f) (jetOrder g) ≤ G.demandOrder at hr
        exact (le_max_right _ _).trans hr
      have hf := ihf horderf x hx hxH hz hreg.1
      have hg := ihg horderg x hx hxH hz hreg.2
      have hqf : (liftedQuotient G H b P f horderf).denominator
          (Fin.append x (H.branch x)) ≠ 0 ∧
          f.eval x = (liftedQuotient G H b P f horderf).numerator
            (Fin.append x (H.branch x)) /
            (liftedQuotient G H b P f horderf).denominator
              (Fin.append x (H.branch x)) := by simpa using hf
      have hqg : (liftedQuotient G H b P g horderg).denominator
          (Fin.append x (H.branch x)) ≠ 0 ∧
          g.eval x = (liftedQuotient G H b P g horderg).numerator
            (Fin.append x (H.branch x)) /
            (liftedQuotient G H b P g horderg).denominator
              (Fin.append x (H.branch x)) := by simpa using hg
      change (liftedQuotient G H b P f horderf).denominator
          (Fin.append x (H.branch x)) *
        (liftedQuotient G H b P g horderg).denominator
          (Fin.append x (H.branch x)) ≠ 0 ∧
        f.eval x * g.eval x =
          ((liftedQuotient G H b P f horderf).numerator
              (Fin.append x (H.branch x)) *
            (liftedQuotient G H b P g horderg).numerator
              (Fin.append x (H.branch x))) /
          ((liftedQuotient G H b P f horderf).denominator
              (Fin.append x (H.branch x)) *
            (liftedQuotient G H b P g horderg).denominator
              (Fin.append x (H.branch x)))
      refine ⟨mul_ne_zero hqf.1 hqg.1, ?_⟩
      rw [hqf.2, hqg.2]
      field_simp [hqf.1, hqg.1]
  | inv f ih =>
      have horderf : jetOrder f ≤ G.demandOrder := by
        change jetOrder f ≤ G.demandOrder at hr
        exact hr
      let q := liftedQuotient G H b P f horderf
      simp only [liftedQuotient]
      have hf := ih horderf x hx hxH hz hreg.1
      have hfval : eval f x = q.numerator (Fin.append x (H.branch x)) /
          q.denominator (Fin.append x (H.branch x)) := by
        simpa only [RationalExpression.Expr.eval] using hf.2
      have hnum : q.numerator (Fin.append x (H.branch x)) ≠ 0 := by
        intro hzero
        apply hreg.2
        rw [hfval, hzero]
        simp
      change q.numerator (Fin.append x (H.branch x)) ≠ 0 ∧
        (f.eval x)⁻¹ = q.denominator (Fin.append x (H.branch x)) /
          q.numerator (Fin.append x (H.branch x))
      refine ⟨hnum, ?_⟩
      change (eval f x)⁻¹ =
        q.denominator (Fin.append x (H.branch x)) /
          q.numerator (Fin.append x (H.branch x))
      rw [hfval]
      field_simp [hf.1, hnum]

noncomputable def generatedEquationQuotient {a n m extra k : ℕ}
    {S : OpenSystem a n m} (G : OpenSystem.Generated S extra)
    (H : RegularGraph (a + n + extra) k) (b : Space ((a + n + extra) + k))
    (P : LiftedGeneratorJets G H b) (e : OpenSystem.Expression S extra)
    (he : e ∈ G.equations) : AnalyticQuotientData b :=
  liftedQuotient G H b P (RationalExpression.compile e)
    ((RationalExpression.compile_jetOrder_le e).trans
      (RationalExpression.derivativeOrder_le_demandOrder G e
        (List.mem_append_left G.margins he)))

theorem generatedEquationQuotient_correct {a n m extra k : ℕ}
    {S : OpenSystem a n m} (G : OpenSystem.Generated S extra)
    (H : RegularGraph (a + n + extra) k) (b : Space ((a + n + extra) + k))
    (P : LiftedGeneratorJets G H b) (e : OpenSystem.Expression S extra)
    (he : e ∈ G.equations) (x : Space (a + n + extra)) (hx : x ∈ G.domain)
    (hxH : x ∈ H.base) (hz : Fin.append x (H.branch x) ∈ P.neighborhood) :
    let Q := generatedEquationQuotient G H b P e he
    Q.denominator (Fin.append x (H.branch x)) ≠ 0 ∧
      e.eval x = Q.numerator (Fin.append x (H.branch x)) /
        Q.denominator (Fin.append x (H.branch x)) := by
  have hreg : e.RegularAt x := hx.2.1 e he
  have hquot := liftedQuotient_correct G H b P (RationalExpression.compile e)
    ((RationalExpression.compile_jetOrder_le e).trans
      (RationalExpression.derivativeOrder_le_demandOrder G e
        (List.mem_append_left G.margins he)))
    x hx hxH hz (RationalExpression.compile_regular e x hx.1 hreg)
  have heval := RationalExpression.compile_eval e x hx.1 hreg
  simpa only [generatedEquationQuotient] using
    And.imp_right (fun h => heval.symm.trans h) hquot

end Hilbert16.DifferentialClearing

namespace Hilbert16.Blueprint.Packages

open Set
open Hilbert16.DifferentialClearing

theorem cleared_finite_differential_closure_proof {a n m extra k : ℕ}
    {S : OpenSystem a n m} (G : OpenSystem.Generated S extra) (hopen : IsOpen G.domain)
    (H : RegularGraph (a + n + extra) k) (b : Space ((a + n + extra) + k))
    (P : LiftedGeneratorJets G H b) :
    Nonempty (ClearedAnalyticGraphSystem G H b) := by
  let first := Hilbert16.Graphs.firstBlockCLM (a + n + extra) k
  let last := Hilbert16.Graphs.lastBlockCLM (a + n + extra) k
  let baseQuot (j : Fin m) := P.equationJet j [] (Nat.zero_le _)
  let generatedQuotient (i : Fin G.equations.length) :=
    Hilbert16.DifferentialClearing.generatedEquationQuotient G H b P
      (G.equations.get i) (List.get_mem G.equations i)
  let domain : Set (Space ((a + n + extra) + k)) :=
    {z | first z ∈ G.domain ∧ first z ∈ H.base ∧ z ∈ H.ambient}
  let equation : Space ((a + n + extra) + k) →
      Space (k + (m + G.equations.length)) := fun z =>
    Fin.append (H.equation z)
      (Fin.append (fun j => (baseQuot j).numerator z)
        (fun i => (generatedQuotient i).numerator z))
  have hfirst (x : Space (a + n + extra)) (y : Space k) :
      first (Fin.append x y) = x := by
    funext j
    simp [first, Hilbert16.Graphs.firstBlockCLM]
  have hlast (x : Space (a + n + extra)) (y : Space k) :
      last (Fin.append x y) = y := by
    funext j
    simp [last, Hilbert16.Graphs.lastBlockCLM]
  have hsplit (z : Space ((a + n + extra) + k)) :
      Fin.append (first z) (last z) = z := by
    simpa [first, last, Hilbert16.Graphs.firstBlockCLM,
      Hilbert16.Graphs.lastBlockCLM] using
      (Fin.append_castAdd_natAdd (f := z))
  have hdomainOpen : IsOpen domain := by
    convert ((hopen.preimage first.continuous).inter
      (H.base_open.preimage first.continuous)).inter H.ambient_open using 1
    ext z
    simp [domain, and_assoc]
  have hequationAnalytic : AnalyticAt ℝ equation b := by
    apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [equation, Fin.append_left]
      exact ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin k => ℝ) j).analyticAt (H.equation b)).comp P.graph_analytic
    · intro t
      refine Fin.addCases ?_ ?_ t
      · intro j
        simp only [equation, Fin.append_right, Fin.append_left]
        exact (baseQuot j).numerator_analytic
      · intro j
        simp only [equation, Fin.append_right, Fin.append_right]
        exact (generatedQuotient j).numerator_analytic
  refine ⟨{
    equationCount := k + (m + G.equations.length)
    equation := equation
    analytic := hequationAnalytic
    domain := domain
    domain_open := hdomainOpen
    retains := by intro z hz; exact hz.1
    neighborhood := P.neighborhood
    neighborhood_open := P.neighborhood_open
    contains := P.contains
    zeros := ?_
  }⟩
  intro z hz
  constructor
  · rintro ⟨hzDomain, heq⟩
    let x := first z
    have hxG : x ∈ G.domain := hzDomain.1
    have hxH : x ∈ H.base := hzDomain.2.1
    have hgraph : H.equation z = 0 := by
      funext j
      have h := congrFun heq (Fin.castAdd (m + G.equations.length) j)
      simpa only [equation, Fin.append_left, Pi.zero_apply] using h
    let y := last z
    have hsplitxy : Fin.append x y = z := by simpa only [x, y] using hsplit z
    have hambient : Fin.append x y ∈ H.ambient := by
      rw [hsplitxy]
      exact hzDomain.2.2
    have hgraph' : H.equation (Fin.append x y) = 0 := by
      rw [hsplitxy]
      exact hgraph
    have hy : y = H.branch x := H.unique x hxH y hambient hgraph'
    have hpoint : Fin.append x (H.branch x) = z := by
      rw [← hy]
      exact hsplitxy
    have hpointN : Fin.append x (H.branch x) ∈ P.neighborhood := by
      rw [hpoint]
      exact hz
    have hbaseNum (j : Fin m) :
        (baseQuot j).numerator (Fin.append x (H.branch x)) = 0 := by
      have hidx := congrFun heq (Fin.natAdd k (Fin.castAdd G.equations.length j))
      simpa only [equation, Fin.append_right, Fin.append_left, Pi.zero_apply,
        ← hpoint] using hidx
    have hgeneratedNum (i : Fin G.equations.length) :
        (generatedQuotient i).numerator (Fin.append x (H.branch x)) = 0 := by
      have hidx := congrFun heq (Fin.natAdd k (Fin.natAdd m i))
      simpa only [equation, Fin.append_right, Fin.append_right, Pi.zero_apply,
        ← hpoint] using hidx
    have hsource : S.equation (S.original extra x) = 0 := by
      funext j
      have hcorr := P.equation_identity j [] (by simp) x hxG hxH hpointN
      rw [hbaseNum j] at hcorr
      simpa [independentJet, Pi.zero_apply] using hcorr.2
    have hgenerated : ∀ e ∈ G.equations, e.eval x = 0 := by
      intro e he
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
      have hcorr := Hilbert16.DifferentialClearing.generatedEquationQuotient_correct
        G H b P (G.equations.get i) (List.get_mem G.equations i) x hxG hxH hpointN
      have hnum := hgeneratedNum i
      have hzero : (G.equations.get i).eval x = 0 := by
        rw [hcorr.2, hnum]
        simp
      simpa only [hi] using hzero
    have hxZero : x ∈ G.zeros := ⟨hxG, hsource, hgenerated⟩
    exact ⟨x, ⟨hxZero, hxH⟩, hpoint⟩
  · rintro ⟨x, ⟨hxZero, hxH⟩, hpoint⟩
    change Fin.append x (H.branch x) = z at hpoint
    rcases hxZero with ⟨hxG, hsource, hgenerated⟩
    have htied := H.tied x hxH
    have hdomain' : Fin.append x (H.branch x) ∈ domain := by
      refine ⟨?_, ?_, htied.1⟩
      · simpa only [hfirst] using hxG
      · simpa only [hfirst] using hxH
    have hgraphEq : equation (Fin.append x (H.branch x)) = 0 := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp only [equation, Fin.append_left]
        exact congrFun htied.2 j
      · intro t
        refine Fin.addCases ?_ ?_ t
        · intro j
          simp only [equation, Fin.append_right, Fin.append_left]
          have hcorr := P.equation_identity j [] (by simp) x hxG hxH (by
            rw [hpoint]
            exact hz)
          have hdiv : (baseQuot j).numerator (Fin.append x (H.branch x)) /
              (baseQuot j).denominator (Fin.append x (H.branch x)) = 0 := by
            rw [← hcorr.2]
            simpa [independentJet, Pi.zero_apply] using congrFun hsource j
          rcases (div_eq_zero_iff).mp hdiv with hnum | hden
          · exact hnum
          · exact (hcorr.1 hden).elim
        · intro i
          simp only [equation, Fin.append_right, Fin.append_right]
          have he : G.equations.get i ∈ G.equations := List.get_mem _ _
          have hcorr := Hilbert16.DifferentialClearing.generatedEquationQuotient_correct
            G H b P (G.equations.get i) he x hxG hxH (by
              rw [hpoint]
              exact hz)
          have hdiv : (generatedQuotient i).numerator (Fin.append x (H.branch x)) /
              (generatedQuotient i).denominator (Fin.append x (H.branch x)) = 0 := by
            rw [← hcorr.2]
            exact hgenerated (G.equations.get i) he
          rcases (div_eq_zero_iff).mp hdiv with hnum | hden
          · exact hnum
          · exact (hcorr.1 hden).elim
    refine ⟨?_, ?_⟩
    · simpa only [hpoint] using hdomain'
    · simpa only [← hpoint] using hgraphEq

#print axioms cleared_finite_differential_closure_proof

end Hilbert16.Blueprint.Packages
