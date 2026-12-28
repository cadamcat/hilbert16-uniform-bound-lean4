import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayExpansion
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayLeading
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ChartRing
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.RawTransition
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetExpansion
import Hilbert16.CleanRoom.Calculus.StagedOrder
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-! # The transition of a re-expanded raw function

Along a node family the pairs of arrays at the two depths expand. At the current node the equations have their
transitions at the inner sheet, vanish on both sheets and have an inverse linear part on the outer one. So the
one-scale theorem gives the transition of a re-expanded raw function: its children are the re-expanded raw functions
of the next depth, read on the outer sheet, with all derivatives in the inputs and every order.
Source: `04-calculus.tex:1005–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

/-- The total exponents of the collisions over a left finite set are left finite. Source: `04-calculus.tex:245–277`. -/
theorem collisions_finite {T : Set ℝ} (fin : ∀ M : ℝ, (T ∩ Iic M).Finite) (S : PositiveImplicitSeeds 1) (M : ℝ) :
    ({g | (collisions fin S g).Nonempty} ∩ Iic M).Finite := by
  have h1 : PrefixLeftFinite (owningExponent '' T) := ⟨fun M => (fin M).subset (by
    rintro a ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, hM⟩
    exact ⟨hv, hM⟩), fun _ => trivial⟩
  have h2 := (implicitSeedGeometry S).prefixLeftFinite.addSubmonoid_closure (implicitSeedGeometry S).positive
  refine ((h1.add h2).1 M).subset ?_
  rintro g ⟨⟨c, hc⟩, hM⟩
  obtain ⟨seed, letters, total⟩ := (mem_collisions fin S g c).mp hc
  refine ⟨⟨owningExponent g, ?_, rfl⟩, hM⟩
  rw [← (Collision.total_eq c g).mpr total]
  exact Set.add_mem_add ⟨_, seed, ScaleRing.owningExponent_head' c.1⟩
    (AddSubmonoid.list_sum_mem _ fun a ha => AddSubmonoid.subset_closure (letters a ha))

/-- The leading coefficients of the inverse of the linear part. Source: `04-calculus.tex:968–977`. -/
theorem solve_leading {m q : ℕ} {R : Type*} [CommRing R] {ρ : ArrayRules m q R}
    (first : ∀ j i, ρ.symbol j i ∈ supportSubring R (firstExponents j)) (positive : ∀ r, Nonneg (ρ.equation r)) (v : R)
    (j : Fin m) (r l : Fin q) : ∃ g : R, ∑ s, ((ρ.solve v).inverse j r s).coeff 0 * ρ.deriv l ((ρ.equation s).coeff 0) =
      if r = l then 1 + (v * (Matrix.det fun r l => ρ.deriv l ((ρ.equation r).coeff 0)) - 1) * g else 0 := by
  have entry := ArrayRules.linearPart_nonneg first positive j
  have inverse (r s : Fin q) : Nonneg ((ρ.solve v).inverse j r s) := matrixReciprocal_support _ v entry r s
  have nonneg : Nonneg (ρ.linearPart j).det := det_mem _ entry
  refine ⟨(geometric (positivePart v (ρ.linearPart j).det) (positivePart_pos v nonneg)).coeff 0, ?_⟩
  have lead (s : Fin q) : (ρ.linearPart j s l).coeff 0 = ρ.deriv l ((ρ.equation s).coeff 0) := by
    change (ρ.D l (headSlice j 0 (ρ.equation s))).coeff 0 = _
    rw [ArrayRules.D_leading first l (ArrayRules.headSlice_nonneg (positive s)), ArrayRules.headSlice_leading]
  have product (s : Fin q) : (((ρ.solve v).inverse j r s) * ρ.linearPart j s l).coeff 0 =
      ((ρ.solve v).inverse j r s).coeff 0 * ρ.deriv l ((ρ.equation s).coeff 0) := by
    rw [← lead s]
    exact (zeroCoefficient m R).map_mul ⟨_, inverse r s⟩ ⟨_, entry s l⟩
  have key := congrArg (fun X => X.coeff 0) (matrixReciprocal_mul v (ρ.linearPart j) r l)
  beta_reduce at key
  rw [coeff_sum] at key
  refine (Finset.sum_congr rfl fun s _ => (product s).symm).trans (key.trans ?_)
  split_ifs with h
  · rw [mul_arrayReciprocal v nonneg, CoefficientArray.coeff_add, Pi.add_apply, CoefficientArray.coeff_one, ite_eq_left rfl,
      coeff_const_mul, ArrayRules.linearPart_leading first positive]
  · rfl

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean sign : Bool} {j : Fin m}
  {I T : Type} [SemilatticeSup T] [OrderBot T] {H : T → Filter I} {Λ : I → ℝ} {X : I → ComplexSpace (n + k)}

namespace NodeFamily

variable (Φ : NodeFamily symbols A clean sign j H Λ X)

/-- An expanded pair has the transition of its leading coefficient. -/
theorem pairs_transition {Y Y'} (h : (Y, Y') ∈ Φ.pairs) {T : Set ℝ} (fin : ∀ M : ℝ, (T ∩ Iic M).Finite)
    (sub : ∀ a, Y'.coeff (unit j a) ≠ 0 → a ∈ T) :
    Φ.sheets.Transition T fin (along Φ.here (Y.coeff 0)) fun a => along Φ.next (Y'.coeff (unit j a)) := by
  intro B
  have near := Expands.on (Φ.mem_pairs.mp h) (cut_zero j.val) (B := B) (G := below fin B) (fun a lt nz =>
    (mem_below fin).mpr ⟨sub a fun z => nz ?_, lt⟩)
  · refine near.same fun i x => ?_
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, zero_add]
    rfl
  · rw [zero_add]
    exact (congrArg (along Φ.next) z).trans (_root_.map_zero _)

/-- The coefficients of the equations at the node, on the old chart. -/
def nodeEquation (r : Fin q) (a : ℝ) : I → ComplexSpace ((n + q) + k) → ℂ :=
  along Φ.next (((openRules symbols A sign j.succ).equation r).coeff (unit j a))

/-- The inverse of the linear part at the node, on the old chart. -/
def nodeInverse (r l : Fin q) : I → ComplexSpace ((n + q) + k) → ℂ :=
  along Φ.next (((rawRules symbols A sign j.succ).inverse j r l).coeff 0)

/-- The equations of the two sheets. Source: `04-calculus.tex:968–977,1005–1031`. -/
theorem equations : Φ.sheets.Equations (fullOwningSeeds P sign j) Φ.nodeEquation Φ.nodeInverse where
  low := Φ.low
  tube r a := Φ.nextTube_raw (s := .equation r) trivial _
  inverse_tube r l := (Φ.nextTube_closed (j.val + 1)).inverse j r l (Nat.lt_succ_self _) 0
  transition := by
    refine ⟨fun r => along Φ.here (((openRules symbols A sign j.castSucc).equation r).coeff 0), fun r =>
      Φ.pairs_transition (Φ.raw_expands (s := .equation r) trivial) _ fun a nz => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := rawArray_ne nz
      have nonneg : 0 ≤ a := unit_nonneg h2
      rcases nonneg.eq_or_lt with e | pos
      · exact Or.inl e.symm
      · refine Or.inr ((fullOwningSeeds_mem P sign j _).mpr ⟨pos, r, ?_⟩)
        have := h1.2 j (Nat.lt_succ_self _)
        rw [unit_coordinates, ite_eq_left rfl] at this
        rcases this with this | ⟨_, z⟩
        · convert this using 1
          swap
          · rfl
          refine congrArg _ (funext fun i => ?_)
          rw [PacketLabel.takePrefix, unit_coordinates, ite_eq_right fun e => i.isLt.ne (congrArg Fin.val e)]
          rfl
        · exact absurd z pos.ne'
    · filter_upwards [Φ.inner_equation] with i hi r
      filter_upwards [hi r] with y hy
      by_cases h : (0 : FlagExponent m) ∈ reachable (sourceAtlas symbols A (.equation r)).tree sign j.castSucc.val ∩
          (nonnegExponents m : Set (FlagExponent m))
      · have := rawArray_of_mem (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) h
        rw [prefixOf_zero] at this
        exact (congrFun (congrFun this (Φ.here i)) _).trans hy
      · have := rawArray_of_notMem (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) h
        exact congrFun (congrFun this (Φ.here i)) _
  outer_zero := by
    filter_upwards [Φ.outer_equation] with i hi r
    filter_upwards [hi r] with y hy
    unfold nodeEquation
    rw [unit_zero]
    by_cases h : (0 : FlagExponent m) ∈ reachable (sourceAtlas symbols A (.equation r)).tree sign j.succ.val ∩
        (nonnegExponents m : Set (FlagExponent m))
    · have := rawArray_of_mem (At := sourceAtlas symbols A) (sign := sign) (p := j.succ) h
      rw [prefixOf_zero] at this
      exact (congrFun (congrFun this (Φ.next i)) _).trans hy
    · have := rawArray_of_notMem (At := sourceAtlas symbols A) (sign := sign) (p := j.succ) h
      exact congrFun (congrFun this (Φ.next i)) _
  inverse := by
    obtain ⟨c, c0, low⟩ := Φ.outer_regular
    obtain ⟨t, smooth⟩ := Order.smooth (SheetPair.Tube.read Φ.sheets Φ.nextTube_jacobian)
    refine ⟨t, ?_⟩
    filter_upwards [Φ.sheets.stages.first (eventually_segments.mp low) t, smooth] with i a s r l
    have at0 := a 0 ⟨le_rfl, zero_le_one⟩
    rw [Φ.sheets.outer_point] at at0
    have nz : readOn Φ.sheets.outer (along Φ.next (zeroJacobian symbols A sign j.succ)) i (X i) ≠ 0 := fun z => by
      change c ≤ ‖readOn Φ.sheets.outer (along Φ.next (zeroJacobian symbols A sign j.succ)) i (X i)‖ at at0
      rw [z, norm_zero] at at0
      exact absurd at0 (not_le.mpr c0)
    filter_upwards [s.continuousAt.eventually_ne nz] with y hy
    obtain ⟨g, hg⟩ := solve_leading (openRules_first symbols A sign j.succ) (openRules_positive symbols A sign j.succ)
      (fun ρ x => (zeroJacobian symbols A sign j.succ ρ x)⁻¹) j r l
    have := congrFun (congrFun hg (Φ.next i)) (Φ.sheets.outer i y)
    rw [Finset.sum_apply, Finset.sum_apply] at this
    unfold nodeEquation
    rw [unit_zero]
    refine this.trans ?_
    split_ifs
    · change 1 + ((zeroJacobian symbols A sign j.succ (Φ.next i) (Φ.sheets.outer i y))⁻¹ *
        zeroJacobian symbols A sign j.succ (Φ.next i) (Φ.sheets.outer i y) - 1) * g (Φ.next i) (Φ.sheets.outer i y) = 1
      have hy' : zeroJacobian symbols A sign j.succ (Φ.next i) (Φ.sheets.outer i y) ≠ 0 := hy
      rw [inv_mul_cancel₀ hy', sub_self, zero_mul, add_zero]
    · rfl

/-- The corrections of the node on the old chart. -/
theorem node_correction (g : ℝ) (r : Fin q) : along Φ.next ((rawRules symbols A sign j.succ).leadingCorrection j g r) =
    SheetPair.correction (fullOwningSeeds P sign j) (unknownCoordinate n k) Φ.nodeEquation Φ.nodeInverse g r := by
  refine (MvPolynomial.hom_eval₂ _ _ (along Φ.next) _).trans ?_
  unfold SheetPair.correction
  congr 1
  funext t
  cases t with
  | inverse r l => rfl
  | tensor a h color r =>
    classical
    change along Φ.next (if a = 0 ∧ h = 0 then 0 else _) = if a = 0 ∧ h = 0 then 0 else _
    split_ifs
    · exact _root_.map_zero _
    · funext i x
      rw [_root_.map_mul]
      change _ * along Φ.next ((rawRules symbols A sign j.succ).coefficientJet _ _) i x = _
      rw [along_jet]
      rfl

/-- The re-expanded raw functions of the children are the re-expanded coefficients of the one-scale theorem. -/
theorem node_reexpanded (α : Space j.castSucc.val) (a : ℝ) :
    along Φ.next (seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2) =
      SheetPair.reexpanded (fullOwningSeeds P sign j) (unknownCoordinate n k) Φ.nodeEquation Φ.nodeInverse
        (fun a => along Φ.next ((parentArray symbols A clean sign j (ofPrefix j.castSucc α)).coeff (unit j a)))
        (collisions (heads_finite j (parentArray symbols A clean sign j (ofPrefix j.castSucc α))) (fullOwningSeeds P sign j)) a := by
  rw [seriesValue_collisions, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold ScaleRing.collisionWeight
  rw [map_sum]
  refine Finset.sum_congr rfl fun color _ => ?_
  rw [_root_.map_mul, map_prod]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun t _ => Φ.node_correction _ _)
  funext i x
  rw [_root_.map_mul]
  change _ * along Φ.next ((rawRules symbols A sign j.succ).coefficientJet _ _) i x = _
  rw [along_jet]
  rfl

/-- The transition of a re-expanded raw function. Source: `04-calculus.tex:1060–1105`. -/
theorem series_transition (α : Space j.castSucc.val) (B : ℝ) :
    ∃ G : Finset ℝ, (∀ a < B, seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ G) ∧
      Order H Λ X B fun i y => seriesValue symbols A clean sign j.castSucc α (Φ.here i) (Φ.sheets.inner i y) -
        ∑ a ∈ G, Complex.exp (-(a : ℂ) * Φ.sheets.rate i (Φ.sheets.inner i y)) *
          seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 (Φ.next i) (Φ.sheets.outer i y) := by
  classical
  let T := parentArray symbols A clean sign j (ofPrefix j.castSucc α)
  let fib := collisions (heads_finite j T) (fullOwningSeeds P sign j)
  have finV := collisions_finite (heads_finite j T) (fullOwningSeeds P sign j)
  have key := SheetPair.Equations.function_series Φ.sheets Φ.equations (finT := heads_finite j T)
    (Φ.pairs_transition (Φ.series_expands (ofPrefix j.castSucc α)) (heads_finite j T) fun a nz zero => nz (by
      rw [← ArrayRules.slice_leading j T a, zero]
      rfl))
    (fun a => Φ.parent_tube _ _) fib (mem_collisions _ _) finV (fun g p hp => ⟨p, hp⟩) B
  refine ⟨below finV B, fun a lt nz => (mem_below finV).mpr ⟨?_, lt⟩, Order.same key fun i y => ?_⟩
  · by_contra none
    refine nz ?_
    rw [seriesValue_collisions]
    exact Finset.sum_eq_zero fun c hc => (none ⟨c, hc⟩).elim
  · simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply]
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun a _ => ?_)
    rw [← Φ.node_reexpanded α a]
    rfl

/-- The re-expanded raw functions of the next depth have order zero, with all derivatives, on the segments between the
sheets. Source: `04-calculus.tex:1018–1049`. -/
theorem series_tube (α : Space j.succ.val) : seriesValue symbols A clean sign j.succ α ∈ Φ.nextTube :=
  (Φ.nextTube_closed j.succ.val).run _ 0 j.succ.val (by simp) (Φ.nextTube_raw (s := .main) trivial) 0

/-- They have order zero on the outer sheet. -/
theorem series_outer (α : Space j.succ.val) : Order H Λ X 0 fun i y =>
    seriesValue symbols A clean sign j.succ α (Φ.next i) (Φ.sheets.outer i y) :=
  SheetPair.Tube.read Φ.sheets (Φ.series_tube α)

/-- The transition of a re-expanded raw function with every truncation which contains its children below a cutoff.
Source: `04-calculus.tex:291–306,1060–1105`. -/
theorem series_truncated (α : Space j.castSucc.val) {B : ℝ} {G : Finset ℝ}
    (complete : ∀ a < B, seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ G) :
    Order H Λ X B fun i y => seriesValue symbols A clean sign j.castSucc α (Φ.here i) (Φ.sheets.inner i y) -
      ∑ a ∈ G, Complex.exp (-(a : ℂ) * Φ.sheets.rate i (Φ.sheets.inner i y)) *
        seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 (Φ.next i) (Φ.sheets.outer i y) := by
  obtain ⟨G', complete', near⟩ := Φ.series_transition α B
  let c : ℝ → I → ComplexSpace (n + k) → ℂ := fun a i y =>
    seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 (Φ.next i) (Φ.sheets.outer i y)
  have zero {a : ℝ} (nz : c a ≠ 0) : seriesValue symbols A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 := fun z =>
    nz (funext fun i => funext fun y => congrFun (congrFun z (Φ.next i)) (Φ.sheets.outer i y))
  have agree := Φ.sheets.ring.sum_agree (G := G') (G' := G) (c := c) (fun a => Φ.series_outer _)
    (fun a => Φ.series_outer _) (B := B) (fun _ _ => rfl) (fun a lt nz => complete' a lt (zero nz))
    (fun a lt nz => complete a lt (zero nz))
  refine (near.add Φ.sheets.stages agree).same fun i y => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply]
  exact sub_add_sub_cancel _ _ _

#print axioms series_transition
#print axioms series_truncated

end NodeFamily

end Hilbert16.CleanRoom.Series
