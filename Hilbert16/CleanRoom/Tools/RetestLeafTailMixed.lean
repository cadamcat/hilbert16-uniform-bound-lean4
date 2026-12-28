import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestLastExpArithmetic
import Hilbert16.CleanRoom.Tools.RetestLastExpCompare
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailPowers
import Hilbert16.CleanRoom.Tools.RetestTailZero
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.Retest.PrefixSupport
/-! # The common arithmetic of a terminal leaf and a band with extra later nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint
open private LeafSeries LeafSeries.support LeafSeries.coef LeafSeries.absent_germ LeafSeries.pairs
  LeafSeries.pairs_finite LeafSeries.mul LeafSeries.constant LeafSeries.scale LeafSeries.posPart
  LeafSeries.pow LeafSeries.Positive LeafSeries.locSum LeafSeries.exp LeafSeries.exists_lower
  LeafSeries.pow_support_lower LeafCoef.germ lastLeaf lastLeaf_self lastLeaf_ne
  from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast

variable {Tag Tag' : Type} {m n k M N K : ℕ} {F : FlagSignature m k} {F' : FlagSignature M K}
  {b : Space n} {c : Space N} {C : PacketCore Tag F n b} {C' : PacketCore Tag' F' N c}
  {D : PacketData C'} {i l : Fin m} {i' : Fin M} {hi' : i'.val+1 < M} {sign : Bool}

/-- The full exponent of a terminal coefficient in a single owning
band. -/
def leafExponent {m : ℕ} (i : Fin m) (a : ℝ) : Retest.FlagExponent m :=
  exponentOfCoordinates m (lastLeaf i a)

theorem leafExponent_zero {m : ℕ} (i : Fin m) : leafExponent i 0 = 0 := by
  unfold leafExponent
  have eq : lastLeaf i 0 = 0 := by
    funext j
    by_cases h : j = i
    · subst j; exact lastLeaf_self i 0
    · exact lastLeaf_ne i 0 h
  rw [eq,exponentOfCoordinates_zero]

theorem leafExponent_add {m : ℕ} (i : Fin m) (a d : ℝ) :
    leafExponent i (a+d) = leafExponent i a + leafExponent i d := by
  have coords : ∀ (M : ℕ) (u v : Retest.FlagExponent M), exponentCoordinates M (u+v) =
      exponentCoordinates M u + exponentCoordinates M v := by
    intro M u v
    induction M with
    | zero => exact Subsingleton.elim _ _
    | succ m ih =>
      funext j
      refine Fin.cases rfl (fun j => ?_) j
      exact congrFun (ih (ofLex u).2 (ofLex v).2) j
  apply (exponentCoordinateEquiv m).symm.injective
  change exponentCoordinates m (leafExponent i (a+d)) = exponentCoordinates m (leafExponent i a + leafExponent i d)
  rw [coords]
  simp only [leafExponent,exponentCoordinates_ofCoordinates]
  funext j
  by_cases h : j = i
  · subst j; simp only [Pi.add_apply,lastLeaf_self]
  · simp only [Pi.add_apply,lastLeaf_ne i _ h,zero_add]

/-- A terminal coefficient is represented at its full exponent in the
new array, with its ordinary germ pulled back. -/
def leafEmbed (φ : ComplexOrdinaryGerm b →+* ComplexOrdinaryGerm c) (i' : Fin M) (a : ℝ) :
    ComplexOrdinaryGerm b →+ HahnSeries (Retest.FlagExponent M) (ComplexOrdinaryGerm c) where
  toFun g := HahnSeries.single (leafExponent i' a) (φ g)
  map_zero' := by rw [map_zero,HahnSeries.single_eq_zero]
  map_add' x y := by rw [map_add,HahnSeries.single_add]

theorem leafEmbed_mul (φ : ComplexOrdinaryGerm b →+* ComplexOrdinaryGerm c) (i' : Fin M)
    (a d : ℝ) (x y : ComplexOrdinaryGerm b) :
    leafEmbed φ i' a x * leafEmbed φ i' d y = leafEmbed φ i' (a+d) (x*y) := by
  change HahnSeries.single (leafExponent i' a) (φ x) * HahnSeries.single (leafExponent i' d) (φ y) =
    HahnSeries.single (leafExponent i' (a+d)) (φ (x*y))
  calc
    _ = HahnSeries.single (leafExponent i' a + leafExponent i' d) (φ x * φ y) := HahnSeries.single_mul_single
    _ = _ := by rw [leafExponent_add i' a d,map_mul φ x y]

/-- When all later nodes of the new band are inserted, each actual
coefficient remains the single old ordinary coefficient with the same
owning exponent. -/
def LeafTailRetained (φ : ComplexOrdinaryGerm b →+* ComplexOrdinaryGerm c)
    (X : LeafSeries C i l sign) (Y : TailSeries C' D i' hi') : Prop :=
  ∀ a, Y.hahnCoefficient a sign = leafEmbed φ i' a (leafGermAt X a)

namespace LeafTailRetained
variable {φ : ComplexOrdinaryGerm b →+* ComplexOrdinaryGerm c}
  {X Z : LeafSeries C i l sign} {Y W : TailSeries C' D i' hi'}

theorem mul (h : LeafTailRetained φ X Y) (g : LeafTailRetained φ Z W) (control : Y.ProductControl W) :
    LeafTailRetained φ (LeafSeries.mul X Z) (Y.mul W control) := by
  classical
  intro a
  rw [TailSeries.hahnCoefficient_mul,leafMul_germ,map_sum]
  let U := (LeafSeries.pairs_finite X Z a).toFinset
  let V := (TailSeries.pairs_finite Y W a).toFinset
  let f := fun q : ℝ × ℝ => Y.hahnCoefficient q.1 sign * W.hahnCoefficient q.2 sign
  let g₀ := fun q : ℝ × ℝ => leafEmbed φ i' a (leafGermAt X q.1 * leafGermAt Z q.2)
  change ∑ q ∈ V, f q = ∑ q ∈ U, g₀ q
  have same (q : ℝ × ℝ) (total : q.1+q.2 = a) : f q = g₀ q := by
    change Y.hahnCoefficient q.1 sign * W.hahnCoefficient q.2 sign = _
    rw [h,g,leafEmbed_mul,total]
  have onlyU : ∀ q ∈ U, q ∉ U ∩ V → g₀ q = 0 := by
    intro q hq hn
    have no : q ∉ V := fun hv => hn (Finset.mem_inter.mpr ⟨hq,hv⟩)
    have total := ((Set.Finite.mem_toFinset _).mp hq).2.2
    rw [← same q total]
    change Y.hahnCoefficient q.1 sign * W.hahnCoefficient q.2 sign = 0
    by_cases keep : q.1 ∈ Y.support
    · have absent : q.2 ∉ W.support := fun hy => no ((Set.Finite.mem_toFinset _).mpr ⟨keep,hy,total⟩)
      rw [TailSeries.hahnCoefficient_absent _ absent,mul_zero]
    · rw [TailSeries.hahnCoefficient_absent _ keep,zero_mul]
  have onlyV : ∀ q ∈ V, q ∉ U ∩ V → f q = 0 := by
    intro q hq hn
    have no : q ∉ U := fun hu => hn (Finset.mem_inter.mpr ⟨hu,hq⟩)
    have total := ((Set.Finite.mem_toFinset _).mp hq).2.2
    rw [same q total]
    change leafEmbed φ i' a (leafGermAt X q.1 * leafGermAt Z q.2) = 0
    by_cases keep : q.1 ∈ LeafSeries.support X
    · have absent : q.2 ∉ LeafSeries.support Z := fun hy => no ((Set.Finite.mem_toFinset _).mpr ⟨keep,hy,total⟩)
      rw [leafGermAt_absent Z _ absent,mul_zero,map_zero]
    · rw [leafGermAt_absent X _ keep,zero_mul,map_zero]
  calc
    _ = ∑ q ∈ U ∩ V, f q := (Finset.sum_subset Finset.inter_subset_right onlyV).symm
    _ = ∑ q ∈ U ∩ V, g₀ q := Finset.sum_congr rfl fun q hq =>
      same q (((Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hq).1).2.2)
    _ = _ := Finset.sum_subset Finset.inter_subset_left onlyU

private theorem locSum (X : ℕ → LeafSeries C i l sign) (Y : ℕ → TailSeries C' D i' hi')
    (h : ∀ j, LeafTailRetained φ (X j) (Y j)) (δ δ' : ℝ) (pos : 0 < δ) (pos' : 0 < δ')
    (bound : ∀ j a, a ∈ LeafSeries.support (X j) → (j : ℝ)*δ ≤ a)
    (bound' : ∀ j a, a ∈ (Y j).support → (j : ℝ)*δ' ≤ a) :
    LeafTailRetained φ (LeafSeries.locSum X δ pos bound) (TailSeries.locSum Y δ' pos' bound') := by
  classical
  intro a
  rw [TailSeries.hahnCoefficient_locSum,leafLocSum_germ,map_sum]
  let U := Finset.range (⌊a/δ⌋₊+1)
  let V := Finset.range (⌊a/δ'⌋₊+1)
  let f := fun j => (Y j).hahnCoefficient a sign
  let g := fun j => leafEmbed φ i' a (leafGermAt (X j) a)
  change ∑ j ∈ V, f j = ∑ j ∈ U, g j
  have onlyU : ∀ j ∈ U, j ∉ U ∩ V → g j = 0 := by
    intro j hj hn
    have late : j ∉ V := fun hm => hn (Finset.mem_inter.mpr ⟨hj,hm⟩)
    have no : a ∉ (Y j).support := by
      intro ha
      apply late
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ pos').mpr (bound' j a ha))))
    change leafEmbed φ i' a (leafGermAt (X j) a) = 0
    rw [← h j a,TailSeries.hahnCoefficient_absent _ no]
  have onlyV : ∀ j ∈ V, j ∉ U ∩ V → f j = 0 := by
    intro j hj hn
    have late : j ∉ U := fun hm => hn (Finset.mem_inter.mpr ⟨hm,hj⟩)
    have no : a ∉ LeafSeries.support (X j) := by
      intro ha
      apply late
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ pos).mpr (bound j a ha))))
    change (Y j).hahnCoefficient a sign = 0
    rw [h j a,leafGermAt_absent (X j) a no,map_zero]
  calc
    _ = ∑ j ∈ U ∩ V, f j := (Finset.sum_subset Finset.inter_subset_right onlyV).symm
    _ = ∑ j ∈ U ∩ V, g j := Finset.sum_congr rfl fun j _ => h j a
    _ = _ := Finset.sum_subset Finset.inter_subset_left onlyU

theorem posPart (h : LeafTailRetained φ X Y) : LeafTailRetained φ (LeafSeries.posPart X) Y.posPart := by
  intro a
  rw [TailSeries.hahnCoefficient_posPart,leafPosPart_germ]
  split_ifs
  · exact (map_zero _).symm
  · exact h a

theorem constant (constants : ∀ z : ℂ, φ (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const) =
    ComplexOrdinaryGerm.ofFun (fun _ : Space N => z) analyticAt_const) (z : ℂ) :
    LeafTailRetained φ (LeafSeries.constant C i l sign z) (TailSeries.constant C' D i' hi' z) := by
  intro a
  rw [TailSeries.hahnCoefficient_constant,leafConstant_germ]
  split_ifs with ha
  · subst a
    change _ = HahnSeries.single (leafExponent i' 0) (φ (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const))
    rw [leafExponent_zero,constants]
  · exact (map_zero _).symm

theorem scale (h : LeafTailRetained φ X Y)
    (constants : ∀ z : ℂ, φ (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ : Space N => z) analyticAt_const) (z : ℂ) :
    LeafTailRetained φ (LeafSeries.scale z X) (TailSeries.scale z Y) := by
  intro a
  rw [TailSeries.hahnCoefficient_scale,leafScale_germ,h]
  have eq : HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space N => z) analyticAt_const) =
      leafEmbed φ i' 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const) := by
    change _ = HahnSeries.single (leafExponent i' 0) _
    rw [leafExponent_zero,constants]
  rw [eq,leafEmbed_mul,zero_add]

theorem pow (h : LeafTailRetained φ X Y)
    (constants : ∀ z : ℂ, φ (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ : Space N => z) analyticAt_const) :
    ∀ (j : ℕ) (u : Y.PowerControl j), LeafTailRetained φ (LeafSeries.pow X j) (Y.pow j u) := by
  intro j
  induction j with
  | zero => intro u; exact constant constants 1
  | succ j ih =>
    intro u
    rw [TailSeries.pow_succ]
    exact (ih u.1).mul h _

theorem exp (h : LeafTailRetained φ X Y)
    (constants : ∀ z : ℂ, φ (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ : Space N => z) analyticAt_const)
    (hx : LeafSeries.Positive X) (hy : Y.Positive) (u : ∀ j, Y.PowerControl j) :
    LeafTailRetained φ (LeafSeries.exp X hx) (Y.exp hy u) := by
  unfold LeafSeries.exp TailSeries.exp
  exact locSum _ _ (fun j => (h.pow constants j (u j)).scale constants ((j.factorial : ℂ)⁻¹)) _ _ _ _ _ _

end LeafTailRetained

#print axioms LeafTailRetained.mul
#print axioms LeafTailRetained.exp

end Hilbert16.OwningSymbols
