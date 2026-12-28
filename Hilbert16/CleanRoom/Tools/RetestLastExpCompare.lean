import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Tools.RetestLastExpArithmetic
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
/-! # Retaining final-band background exponential coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Filter Hilbert16.Blueprint
open scoped Topology
open private LeafCoef LeafCoef.germ LeafCoef.exp LeafSeries LeafSeries.support LeafSeries.coef
  LeafSeries.absent_germ LeafSeries.constant LeafSeries.scale LeafSeries.mulCoef LeafSeries.posPart
  LeafSeries.pairs LeafSeries.pairs_finite LeafSeries.mul LeafSeries.pow LeafSeries.Positive
  LeafSeries.exists_lower LeafSeries.pow_support_lower LeafSeries.locSum LeafSeries.exp
  LeafSeries.posPart_positive expGerm lastBackgroundSeries lastExpSeries
  from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast

variable {Tag Tag' : Type} {m n k M N K : ℕ} {F : FlagSignature m k} {F' : FlagSignature M K}
  {b : Space n} {c : Space N} {C : PacketCore Tag F n b} {C' : PacketCore Tag' F' N c}
  {i l : Fin m} {i' l' : Fin M} {sign : Bool}
  (φ : ComplexOrdinaryGerm b →+* ComplexOrdinaryGerm c)

/-- Compare the actual terminal leaf-series germs at the same extracted
exponent. The comparison allows additional syntactic zero children. -/
def LeafSeriesRetained (X : LeafSeries C i l sign) (Y : LeafSeries C' i' l' sign) : Prop :=
  ∀ a, leafGermAt Y a = φ (leafGermAt X a)

namespace LeafSeriesRetained

variable {φ} {X Z : LeafSeries C i l sign} {Y W : LeafSeries C' i' l' sign}

theorem mul (h : LeafSeriesRetained φ X Y) (g : LeafSeriesRetained φ Z W) :
    LeafSeriesRetained φ (LeafSeries.mul X Z) (LeafSeries.mul Y W) := by
  classical
  intro a
  rw [leafMul_germ,leafMul_germ,map_sum]
  let U := (LeafSeries.pairs_finite X Z a).toFinset
  let V := (LeafSeries.pairs_finite Y W a).toFinset
  let f := fun q : ℝ × ℝ => leafGermAt Y q.1 * leafGermAt W q.2
  let g₀ := fun q : ℝ × ℝ => φ (leafGermAt X q.1 * leafGermAt Z q.2)
  change ∑ q ∈ V, f q = ∑ q ∈ U, g₀ q
  have same (q : ℝ × ℝ) : f q = g₀ q := by
    change leafGermAt Y q.1 * leafGermAt W q.2 = _
    rw [h,g]
    exact (map_mul φ _ _).symm
  have onlyU : ∀ q ∈ U, q ∉ U ∩ V → g₀ q = 0 := by
    intro q hq hn
    have no : q ∉ V := fun hv => hn (Finset.mem_inter.mpr ⟨hq,hv⟩)
    have sum := ((Set.Finite.mem_toFinset _).mp hq).2.2
    rw [← same]
    change leafGermAt Y q.1 * leafGermAt W q.2 = 0
    by_cases keep : q.1 ∈ LeafSeries.support Y
    · have absent : q.2 ∉ LeafSeries.support W := fun hy => no ((Set.Finite.mem_toFinset _).mpr ⟨keep,hy,sum⟩)
      rw [leafGermAt_absent W _ absent,mul_zero]
    · rw [leafGermAt_absent Y _ keep,zero_mul]
  have onlyV : ∀ q ∈ V, q ∉ U ∩ V → f q = 0 := by
    intro q hq hn
    have no : q ∉ U := fun hu => hn (Finset.mem_inter.mpr ⟨hu,hq⟩)
    have sum := ((Set.Finite.mem_toFinset _).mp hq).2.2
    rw [same]
    change φ (leafGermAt X q.1 * leafGermAt Z q.2) = 0
    by_cases keep : q.1 ∈ LeafSeries.support X
    · have absent : q.2 ∉ LeafSeries.support Z := fun hy => no ((Set.Finite.mem_toFinset _).mpr ⟨keep,hy,sum⟩)
      rw [leafGermAt_absent Z _ absent,mul_zero,map_zero]
    · rw [leafGermAt_absent X _ keep,zero_mul,map_zero]
  calc
    _ = ∑ q ∈ U ∩ V, f q := (Finset.sum_subset Finset.inter_subset_right onlyV).symm
    _ = ∑ q ∈ U ∩ V, g₀ q := Finset.sum_congr rfl fun q _ => same q
    _ = _ := Finset.sum_subset Finset.inter_subset_left onlyU

private theorem locSum (X : ℕ → LeafSeries C i l sign) (Y : ℕ → LeafSeries C' i' l' sign)
    (h : ∀ j, LeafSeriesRetained φ (X j) (Y j)) (δ δ' : ℝ) (pos : 0 < δ) (pos' : 0 < δ')
    (bound : ∀ j a, a ∈ LeafSeries.support (X j) → (j : ℝ)*δ ≤ a)
    (bound' : ∀ j a, a ∈ LeafSeries.support (Y j) → (j : ℝ)*δ' ≤ a) :
    LeafSeriesRetained φ (LeafSeries.locSum X δ pos bound) (LeafSeries.locSum Y δ' pos' bound') := by
  classical
  intro a
  rw [leafLocSum_germ,leafLocSum_germ,map_sum]
  let U := Finset.range (⌊a/δ⌋₊+1)
  let V := Finset.range (⌊a/δ'⌋₊+1)
  let f := fun j => leafGermAt (Y j) a
  let g := fun j => φ (leafGermAt (X j) a)
  change ∑ j ∈ V, f j = ∑ j ∈ U, g j
  have onlyU : ∀ j ∈ U, j ∉ U ∩ V → g j = 0 := by
    intro j hj hn
    have late : j ∉ V := fun hm => hn (Finset.mem_inter.mpr ⟨hj,hm⟩)
    have no : a ∉ LeafSeries.support (Y j) := by
      intro ha
      apply late
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ pos').mpr (bound' j a ha))))
    change φ (leafGermAt (X j) a) = 0
    rw [← h j a,leafGermAt_absent (Y j) a no]
  have onlyV : ∀ j ∈ V, j ∉ U ∩ V → f j = 0 := by
    intro j hj hn
    have late : j ∉ U := fun hm => hn (Finset.mem_inter.mpr ⟨hm,hj⟩)
    have no : a ∉ LeafSeries.support (X j) := by
      intro ha
      apply late
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ pos).mpr (bound j a ha))))
    change leafGermAt (Y j) a = 0
    rw [h j a,leafGermAt_absent (X j) a no,map_zero]
  calc
    _ = ∑ j ∈ U ∩ V, f j := (Finset.sum_subset Finset.inter_subset_right onlyV).symm
    _ = ∑ j ∈ U ∩ V, g j := Finset.sum_congr rfl fun j _ => h j a
    _ = _ := Finset.sum_subset Finset.inter_subset_left onlyU

theorem posPart (h : LeafSeriesRetained φ X Y) :
    LeafSeriesRetained φ (LeafSeries.posPart X) (LeafSeries.posPart Y) := by
  intro a
  rw [leafPosPart_germ,leafPosPart_germ]
  split_ifs
  · exact (map_zero φ).symm
  · exact h a

theorem const (constants : ∀ z : ℂ, φ (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const) =
    ComplexOrdinaryGerm.ofFun (fun _ : Space N => z) analyticAt_const) (z : ℂ) :
    LeafSeriesRetained φ (LeafSeries.constant C i l sign z) (LeafSeries.constant C' i' l' sign z) := by
  intro a
  rw [leafConstant_germ,leafConstant_germ]
  split_ifs
  · exact (constants z).symm
  · exact (map_zero φ).symm

theorem scale (h : LeafSeriesRetained φ X Y)
    (constants : ∀ z : ℂ, φ (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ : Space N => z) analyticAt_const) (z : ℂ) :
    LeafSeriesRetained φ (LeafSeries.scale z X) (LeafSeries.scale z Y) := by
  intro a
  rw [leafScale_germ,leafScale_germ,h,map_mul,constants]

theorem pow (h : LeafSeriesRetained φ X Y)
    (constants : ∀ z : ℂ, φ (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ : Space N => z) analyticAt_const) :
    ∀ j : ℕ, LeafSeriesRetained φ (LeafSeries.pow X j) (LeafSeries.pow Y j) := by
  intro j
  induction j with
  | zero => exact const constants 1
  | succ j ih => exact ih.mul h

/-- The locally finite exponential of the positive part is retained
with its factorial coefficients, irrespective of differing zero support. -/
theorem exp (h : LeafSeriesRetained φ X Y)
    (constants : ∀ z : ℂ, φ (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ : Space N => z) analyticAt_const)
    (hx : LeafSeries.Positive X) (hy : LeafSeries.Positive Y) : LeafSeriesRetained φ (LeafSeries.exp X hx) (LeafSeries.exp Y hy) := by
  unfold LeafSeries.exp
  exact locSum _ _ (fun j => (h.pow constants j).scale constants ((j.factorial : ℂ)⁻¹)) _ _ _ _ _ _

end LeafSeriesRetained

/-- The ordinary exponential germ is independent of the chosen
analytic representative. -/
theorem expGerm_ofFun (f : Space n → ℂ) (hf : AnalyticAt ℝ f b) :
    expGerm (ComplexOrdinaryGerm.ofFun f hf) =
      ComplexOrdinaryGerm.ofFun (fun x => Complex.exp (f x))
        ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp hf) := by
  unfold expGerm
  apply (ComplexOrdinaryGerm.ofFun_eq_iff _ _).mpr
  exact (Germ.coe_eq.mp (ComplexOrdinaryGerm.germ_representative (ComplexOrdinaryGerm.ofFun f hf))).mono
    (fun x h => congrArg Complex.exp h)

/-- The ordinary part of a background exponential commutes with the
retained ordinary coordinate map. -/
theorem expGerm_pullback (π : Space N →L[ℝ] Space n) (base : π c = b)
    (g : ComplexOrdinaryGerm b) :
    ComplexOrdinaryGerm.pullback π (π.analyticAt c) base (expGerm g) =
      expGerm (ComplexOrdinaryGerm.pullback π (π.analyticAt c) base g) := by
  obtain ⟨f,eq,an⟩ := g.property
  have read : g = ComplexOrdinaryGerm.ofFun f an := Subtype.ext eq.symm
  rw [read,expGerm_ofFun,ComplexOrdinaryGerm.pullback_ofFun,ComplexOrdinaryGerm.pullback_ofFun,expGerm_ofFun]
  rfl

/-- The actual terminal background exponential uses the ordinary
exponential of its zero coefficient and the positive-power series. -/
theorem lastExpSeries_retained
    (keep : LeafSeriesRetained φ (lastBackgroundSeries C i l sign) (lastBackgroundSeries C' i' l' sign))
    (constants : ∀ z : ℂ, φ (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ : Space N => z) analyticAt_const)
    (expOrd : ∀ g, φ (expGerm g) = expGerm (φ g)) :
    LeafSeriesRetained φ (lastExpSeries C i l sign) (lastExpSeries C' i' l' sign) := by
  intro a
  unfold lastExpSeries
  rw [leafMulCoef_germ,leafMulCoef_germ,map_mul]
  change expGerm (leafGermAt (lastBackgroundSeries C' i' l' sign) 0) * _ =
    φ (expGerm (leafGermAt (lastBackgroundSeries C i l sign) 0)) * _
  rw [keep 0,expOrd]
  congr 1
  exact (keep.posPart.exp constants (LeafSeries.posPart_positive _) (LeafSeries.posPart_positive _)) a

#print axioms expGerm_pullback
#print axioms lastExpSeries_retained

end Hilbert16.OwningSymbols
