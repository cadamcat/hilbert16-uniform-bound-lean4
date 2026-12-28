import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodeStep
import Hilbert16.CleanRoom.Calculus.OldDemands
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PlaceReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.Retest.PrefixSupport
/-! # The bounds of two adjacent sheets pay the demands of a node

At a node let the two sheets have bounded derivatives, let the rate and the old raw functions on the segment between them have
derivatives below a small power of the own exponential, with defects below a high power of its inverse, and let the old transitions be
bounded at their budgets. Then the equations pay the order of the step, and with it all demands of the node are met far out.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–996`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.Retest (FlagExponent)
open scoped Topology

/-- The derivatives of a difference. -/
theorem jet_sub_at {d : ℕ} {f g : ComplexSpace d → ℂ} {x : ComplexSpace d} (hf : SmoothAt f x) (hg : SmoothAt g x)
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (fun y => f y - g y) =ᶠ[𝓝 x] fun y => complexIndependentJet w f y - complexIndependentJet w g y := by
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons s w ih =>
    rw [jet_cons, jet_cons, jet_cons]
    refine (slotD_congr ih s).trans ?_
    have h := slotD_combination (hf.jet w) (hg.jet w) 1 (-1) s
    simpa [sub_eq_add_neg] using h

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool) {sign : Bool} {j : Fin m}

/-- The bounds of a node which do not know the order of its step: `N` derivatives, the power `δ` for the rate and the raw functions at
the labels of `Y`, the order `a` for their defects, the lower bound `c` of the Jacobian, one constant `K`, and an isomorphism near the
derivatives of the outer equations on the segment. Source: `04-calculus.tex:46–77,95–127,839–869,889–925`. -/
structure NodeReads (g : GraphNode G sign j) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (Y : Finset (Source m q × FlagExponent m)) (N : ℕ)
    (δ a c K : ℝ) : Prop where
  solves : g.Solves symbols A
  inner : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N + 1 →
    ‖complexVectorJet w ((G.atDepth sign j.castSucc).value g.inner.representative) g.point‖ ≤ K
  outer : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N + 1 →
    ‖complexVectorJet w ((G.atDepth sign j.succ).value g.outer.representative) g.point‖ ≤ K
  rate : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
    ‖complexIndependentJet w (g.toNode symbols A).rate ((g.toNode symbols A).inner g.point)‖ ≤ K * Real.exp (δ * (g.toNode symbols A).scale)
  raws : ∀ x ∈ Y, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A clean sign x.1 (j.val + 1) → ∀ t ∈ Icc (0 : ℝ) 1,
    LiftedBound ((sourceAtlas symbols A x.1).raw sign ⟨j.succ, prefixOf j.succ x.2⟩) (G.erase g.nextLift)
      ((g.toNode symbols A).between t g.point) N (K * Real.exp (δ * (g.toNode symbols A).scale))
      (K * Real.exp (-a * (g.toNode symbols A).scale))
  inner_regular : c ≤ ‖zeroJacobian symbols A sign j.castSucc (.full (G.erase g.lift)) ((g.toNode symbols A).inner g.point)‖
  outer_regular : ∀ t ∈ Icc (0 : ℝ) 1,
    c ≤ ‖zeroJacobian symbols A sign j.succ (.full (G.erase g.nextLift)) ((g.toNode symbols A).between t g.point)‖
  margin : ∀ t ∈ Icc (0 : ℝ) 1, ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp
    ((fderiv ℝ (fun x r => Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := j.succ) (.equation r) 0 (.full (G.erase g.nextLift)) x)
      ((g.toNode symbols A).between t g.point)).comp (unknownInclusion n k q))‖ ≤ 1 / 2

/-- The old transitions of a node at the labels of `Z` and one budget. Source: `04-calculus.tex:95–109,280–306,494–537`. -/
def NodeTransitions (g : GraphNode G sign j) (Z : Finset (Source m q × FlagExponent m)) (β : ℝ) (N : ℕ) (K : ℝ) : Prop :=
  ∀ x ∈ Z, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A clean sign x.1 j.val →
    ∃ T : Finset ℝ, (g.toNode symbols A).Between clean x.1 x.2 β (max 0 β + 1) T ∧
      SmoothAt ((g.toNode symbols A).cutRemainder x.1 x.2 T) ((g.toNode symbols A).inner g.point) ∧
      ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
        ‖complexIndependentJet w ((g.toNode symbols A).cutRemainder x.1 x.2 T) ((g.toNode symbols A).inner g.point)‖ ≤
          K * Real.exp (-β * (g.toNode symbols A).scale)

open Classical in
/-- The equations at the zero prefix. -/
def equationLabels (m q : ℕ) : Finset (Source m q × FlagExponent m) := Finset.univ.image fun r : Fin q => (Source.equation r, 0)

theorem mem_equationLabels (r : Fin q) : ((Source.equation r, 0) : Source m q × FlagExponent m) ∈ equationLabels m q := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_univ r)

variable (S) in
open Classical in
/-- The labels of the children of the equations at the zero prefix below the budget two. -/
def equationKids (sign : Bool) (j : Fin m) : Finset (Source m q × FlagExponent m) :=
  Finset.univ.biUnion fun r : Fin q => (kids symbols A clean sign j (.equation r) 0 (max 0 1 + 1)).image fun a => (Source.equation r, 0 + unit j a)

variable {symbols A clean}

theorem mem_equationKids {r : Fin q} {a : ℝ} (h : a ∈ kids symbols A clean sign j (.equation r) 0 (max 0 1 + 1)) :
    ((Source.equation r, 0 + unit j a) : Source m q × FlagExponent m) ∈ equationKids S symbols A clean sign j := by
  classical
  exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_image_of_mem _ h⟩

variable (symbols A clean) in
open Classical in
/-- Finitely many old items fix a budget, the labels of the old transitions and some further old items. Every finite set of demands at
items with these transitions is paid far out by the bounds of the node at the raw labels of the items, of the further ones and of the
children of the equations, with a number of derivatives, a power and an order.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–996`. -/
theorem node_pays_closed (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) {c gain p : ℝ} (c0 : 0 < c) (gain0 : 0 < gain) (lt : gain < p) (p1 : p ≤ 1)
    (least : ∀ r, ∀ a ∈ kids symbols A clean sign j (.equation r) 0 (max 0 1 + 1), a = 0 ∨ p ≤ a) (t : Finset (OldItem m q)) :
    ∃ (β : ℝ) (extra : Finset (OldItem m q)), TransitionExtras j t extra ∧ ∀ t₁ : Finset (OldItem m q),
      (∀ s ν B, OldItem.transition s ν B ∈ t₁ → OldItem.transition s ν B ∈ t) → ∀ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within t₁) →
      ∃ (N : ℕ) (δ a : ℝ), 0 < δ ∧ 0 ≤ a ∧ ∀ K : ℝ, ∃ far : ℝ, ∀ g : GraphNode G sign j, far ≤ (g.toNode symbols A).scale →
        NodeReads symbols A clean g J (rawLabels (t₁ ∪ extra) ∪ equationKids S symbols A clean sign j) N δ a c K →
        NodeTransitions symbols A clean g (transitionLabels t) β N K →
        NodeTransitions symbols A clean g (equationLabels m q) 1 N K → ∀ d ∈ X, (g.toNode symbols A).Meets clean gain c d := by
  classical
  have p0 : 0 < p := gain0.trans lt
  obtain ⟨β, extra, origin, stage⟩ := request_pays_closed (symbols := symbols) (A := A) (sign := sign) (j := j) clean c gain0 le_rfl t
  refine ⟨β, extra, origin, fun t₁ inT X within => ?_⟩
  obtain ⟨N₁, δ₁, a₁, δ0, pay⟩ := stage t₁ inT X within
  obtain ⟨N₂, order⟩ := NodePoint.step_order_payment (symbols := symbols) (A := A) (clean := clean) (sign := sign) (j := j) (J := J) (c := c)
    one_pos p0 c0 least N₁ (sub_pos.mpr lt)
  let ν : ℝ := 1 / ((N₂ : ℝ) + 1)
  have ν0 : 0 < ν := by positivity
  refine ⟨max N₁ N₂, min δ₁ (ν / 2), max a₁ p, lt_min δ0 (by positivity), p0.le.trans (le_max_right _ _), fun K => ?_⟩
  let K' := max 1 K
  have K1 : 1 ≤ K' := le_max_left _ _
  have K0 : 0 < K' := zero_lt_one.trans_le K1
  obtain ⟨far, hfar⟩ := pay K'
  refine ⟨max far (max N₂ (Real.log (2 * K') / (ν / 2))), fun g distance reads trans zero => ?_⟩
  let z := g.toNode symbols A
  have s₁ : far ≤ z.scale := (le_max_left _ _).trans distance
  have s₂ : (N₂ : ℝ) ≤ z.scale := ((le_max_left _ _).trans (le_max_right _ _)).trans distance
  have s0 : 0 ≤ z.scale := (Nat.cast_nonneg _).trans s₂
  have big : 2 * K' ≤ Real.exp (ν / 2 * z.scale) := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans distance
    rw [div_le_iff₀ (by positivity)] at h
    rw [← Real.log_le_iff_le_exp (by positivity)]
    linarith
  have one : 1 ≤ Real.exp (ν / 2 * z.scale) := Real.one_le_exp (by positivity)
  have twice : Real.exp (ν / 2 * z.scale) * Real.exp (ν / 2 * z.scale) = Real.exp (ν * z.scale) := by
    rw [← Real.exp_add]
    ring_nf
  have small : 2 * K' ≤ Real.exp (ν * z.scale) := by nlinarith
  have power : K * Real.exp (min δ₁ (ν / 2) * z.scale) ≤ Real.exp (ν * z.scale) := by
    calc _ ≤ K' * Real.exp (ν / 2 * z.scale) := mul_le_mul (le_max_right _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) s0)) (Real.exp_pos _).le K0.le
      _ ≤ Real.exp (ν / 2 * z.scale) * Real.exp (ν / 2 * z.scale) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := twice
  have down {β' : ℝ} (le : p ≤ β') : K * Real.exp (-β' * z.scale) ≤ Real.exp (-(p - ν) * z.scale) := by
    have e : Real.exp (-(p - ν) * z.scale) = Real.exp (ν * z.scale) * Real.exp (-p * z.scale) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    exact mul_le_mul ((le_max_right _ _).trans (by linarith : K' ≤ _)) (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (Real.exp_pos _).le
  -- the inputs of the two sheets
  have innerS (l) : SmoothAt (fun y => (G.atDepth sign j.castSucc).value g.inner.representative y l) g.point :=
    contDiffAt_pi.mp (((G.atDepth sign j.castSucc).smooth g.inner.representative).contDiffAt
      (((G.atDepth sign j.castSucc).domain_open _).mem_nhds g.inner.contains)) l
  have outerS (l) : SmoothAt (fun y => (G.atDepth sign j.succ).value g.outer.representative y l) g.point :=
    contDiffAt_pi.mp (((G.atDepth sign j.succ).smooth g.outer.representative).contDiffAt
      (((G.atDepth sign j.succ).domain_open _).mem_nhds g.outer.contains)) l
  have stepS (r) : SmoothAt (z.step r) g.point := (innerS r).sub (outerS r)
  have outerJets : ∀ l s, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ max N₁ N₂ →
      ‖complexIndependentJet w (slotD s fun y => (G.atDepth sign j.succ).graphInput g.outer.representative y l) g.point‖ ≤ K' :=
    fun l s w hw => sheet_input_jets g.outer reads.outer l s w hw
  have stepJets : ∀ r, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ max N₁ N₂ + 1 →
      ‖complexIndependentJet w (z.step r) g.point‖ ≤ 2 * K' := fun r w hw => by
    rw [show z.step r = fun y => (G.atDepth sign j.castSucc).value g.inner.representative y r -
      (G.atDepth sign j.succ).value g.outer.representative y r from rfl, (jet_sub_at (innerS r) (outerS r) w).eq_of_nhds]
    have h₁ : ‖complexIndependentJet w (fun y => (G.atDepth sign j.castSucc).value g.inner.representative y r) g.point‖ ≤ K :=
      (norm_le_pi_norm (complexVectorJet w ((G.atDepth sign j.castSucc).value g.inner.representative) g.point) r).trans
        (reads.inner w hw)
    have h₂ : ‖complexIndependentJet w (fun y => (G.atDepth sign j.succ).value g.outer.representative y r) g.point‖ ≤ K :=
      (norm_le_pi_norm (complexVectorJet w ((G.atDepth sign j.succ).value g.outer.representative) g.point) r).trans
        (reads.outer w hw)
    have : K ≤ K' := le_max_right 1 K
    exact (norm_sub_le _ _).trans (by linarith)
  have rateS : SmoothAt z.rate (z.inner g.point) := by
    rw [show z.inner g.point = (G.atDepth sign j.castSucc).graphInput g.inner.representative g.point by rw [GraphNode.toNode_inner]]
    exact SmoothAt.cexp (LiftedBound.smooth_value _ g.log)
  have kid {r : Fin q} {a : ℝ} (ha : a ∈ kids symbols A clean sign j (.equation r) 0 (max 0 1 + 1)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (reads.raws _ (Finset.mem_union_right (rawLabels (t₁ ∪ extra)) (mem_equationKids ha)) trivial
      ((kids_finite symbols A clean sign j (.equation r) 0 (max 0 1 + 1)).mem_toFinset.mp ha).2.2 t ht).reading
  have zeroKid (r : Fin q) := NodePoint.zero_kid symbols A (clean := clean) sign j r (B := max 0 1 + 1) (by positivity)
  have label : prefixOf j.succ ((0 : FlagExponent m) + unit j 0) = 0 := by rw [unit_zero, add_zero, prefixOf_zero]
  have crude : z.Crude clean J 1 p c N₂ :=
    { far := s₂
      outer_smooth := fun l => contDiffAt_pi.mp (((G.atDepth sign j.succ).graphInput_smooth g.outer.representative).contDiffAt
        (((G.atDepth sign j.succ).domain_open _).mem_nhds g.outer.contains)) l
      outer := fun l s w hw => (outerJets l s w (hw.trans (le_max_right _ _))).trans (by linarith)
      step_smooth := stepS
      step := fun r s w hw => by
        rw [← jet_concat]
        have long : (w ++ [s]).length ≤ max N₁ N₂ + 1 := by
          have := hw.trans (le_max_right N₁ N₂)
          simpa using this
        exact (stepJets r _ long).trans small
      rate_smooth := rateS
      rate := fun w hw => (reads.rate w (hw.trans (le_max_right _ _))).trans power
      raw_smooth := fun r a ha t ht => (kid ha t ht).1
      raw := fun r a ha t ht w hw => ((kid ha t ht).2 w (hw.trans (le_max_right _ _))).1.trans power
      anti := fun r l t ht w hw => by
        have h := ((kid (zeroKid r) t ht).2 w (hw.trans (le_max_right _ _))).2 l
        rw [label] at h
        exact h.trans (down (le_max_right _ _))
      transition := fun r => by
        obtain ⟨T, between, smooth, bound⟩ := zero _ (mem_equationLabels r) trivial ⟨zero_reached _ _ _, (nonnegExponents m).zero_mem⟩
        exact ⟨T, between, smooth, fun w hw => (bound w (hw.trans (le_max_right _ _))).trans (down p1)⟩
      low := by
        have h := reads.outer_regular 1 ⟨zero_le_one, le_rfl⟩
        exact h
      margin := reads.margin }
  have step := order z reads.solves.exact crude
  refine hfar z reads.solves.exact s₁ (estimates_of_bounds g (fun l s w hw => outerJets l s w (hw.trans (le_max_left _ _))) (fun r w hw => ?_)
    (fun w hw => ?_) (fun x hx at' hν t ht => ?_) (fun x hx at' hν => ?_) reads.inner_regular reads.outer_regular)
  · refine (step r w hw).trans ?_
    rw [sub_sub_cancel]
    exact le_mul_of_one_le_left (Real.exp_pos _).le K1
  · refine (reads.rate w (hw.trans (le_max_left _ _))).trans (mul_le_mul (le_max_right _ _) ?_ (Real.exp_pos _).le K0.le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) s0)
  · refine (reads.raws x (Finset.mem_union_left _ hx) at' hν t ht).mono (le_max_left _ _) (mul_le_mul (le_max_right _ _) ?_ (Real.exp_pos _).le K0.le)
      (mul_le_mul (le_max_right _ _) ?_ (Real.exp_pos _).le K0.le)
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) s0)
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) s0)
  · obtain ⟨T, between, smooth, bound⟩ := trans x hx at' hν
    exact ⟨T, between, smooth, fun w hw => (bound w (hw.trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩

variable (symbols A clean) in
/-- Finitely many old items fix a budget and the labels of the old transitions and of the old raw functions. Every finite set of demands
at these items is paid far out by the bounds of the node with a number of derivatives, a power and an order.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–996`. -/
theorem node_pays (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) {c gain p : ℝ} (c0 : 0 < c) (gain0 : 0 < gain) (lt : gain < p) (p1 : p ≤ 1)
    (least : ∀ r, ∀ a ∈ kids symbols A clean sign j (.equation r) 0 (max 0 1 + 1), a = 0 ∨ p ≤ a) (t : Finset (OldItem m q)) :
    ∃ (β : ℝ) (Z Y : Finset (Source m q × FlagExponent m)), ∀ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within t) →
      ∃ (N : ℕ) (δ a : ℝ), 0 < δ ∧ 0 ≤ a ∧ ∀ K : ℝ, ∃ far : ℝ, ∀ g : GraphNode G sign j, far ≤ (g.toNode symbols A).scale →
        NodeReads symbols A clean g J Y N δ a c K → NodeTransitions symbols A clean g Z β N K →
        NodeTransitions symbols A clean g (equationLabels m q) 1 N K → ∀ d ∈ X, (g.toNode symbols A).Meets clean gain c d := by
  obtain ⟨β, extra, _, pay⟩ := node_pays_closed symbols A clean J c0 gain0 lt p1 least t
  exact ⟨β, transitionLabels t, _, pay t (fun _ _ _ h => h)⟩

#print axioms node_pays_closed
#print axioms node_pays

end Hilbert16.CleanRoom.Series
