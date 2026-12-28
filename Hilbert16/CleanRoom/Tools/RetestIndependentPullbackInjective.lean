import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestIndependentUnknownArrays
/-! # The independent ambient ordinary pullback preserves nonzero germs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {r : ℕ} {u : Space r}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)

/-- The ambient ordinary projection fixes the original unknown block and
selects the retained ordinary coordinates, so its pullback of analytic
ordinary germs is injective. -/
theorem independentCoefficientPullback_injective
    (select : ∀ (t : Space D.n) (x : Space r), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x) :
    Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) := by
  let insertOrd : Space E.n → Space D.n := fun x j =>
    if h : j ∈ range p.ordinary then x h.choose else D.b j
  let left : Space (E.n+r) → Space E.n := fun x j => x (Fin.castAdd r j)
  let right : Space (E.n+r) → Space r := fun x j => x (Fin.natAdd E.n j)
  let insert : Space (E.n+r) → Space (D.n+r) := fun x => Fin.append (insertOrd (left x)) (right x)
  have continuousInsert : Continuous insert := by
    apply continuous_pi
    intro j
    induction j using Fin.addCases with
    | left j =>
      by_cases h : j ∈ range p.ordinary
      · simpa only [insert,Fin.append_left,insertOrd,dif_pos h,left] using
          (continuous_apply (Fin.castAdd r h.choose) : Continuous (fun x : Space (E.n+r) => x (Fin.castAdd r h.choose)))
      · simpa only [insert,Fin.append_left,insertOrd,dif_neg h] using
          (continuous_const : Continuous (fun _ : Space (E.n+r) => D.b j))
    | right j => simpa only [insert,Fin.append_right,right] using
        (continuous_apply (Fin.natAdd E.n j) : Continuous (fun x : Space (E.n+r) => x (Fin.natAdd E.n j)))
  have center : insert (Fin.append E.b u) = Fin.append D.b u := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      by_cases h : j ∈ range p.ordinary
      · simpa only [insert,Fin.append_left,insertOrd,dif_pos h,left,h.choose_spec] using (p.base h.choose).symm
      · simp only [insert,Fin.append_left,insertOrd,dif_neg h]
    | right j => simp only [insert,Fin.append_right,right]
  have retained (x : Space (E.n+r)) : π (insert x) = x := by
    change π (Fin.append (insertOrd (left x)) (right x)) = x
    rw [select]
    funext j
    induction j using Fin.addCases with
    | left j =>
      let h : p.ordinary j ∈ range p.ordinary := ⟨j,rfl⟩
      rw [Fin.append_left]
      change (if h : p.ordinary j ∈ range p.ordinary then left x h.choose else D.b (p.ordinary j)) = left x j
      rw [dif_pos h,p.ordinary.injective h.choose_spec]
    | right j => simp only [Fin.append_right,right]
  have tends : Tendsto insert (𝓝 (Fin.append E.b u)) (𝓝 (Fin.append D.b u)) := center ▸ continuousInsert.continuousAt
  intro f g same
  apply Subtype.ext
  have val := congrArg Subtype.val same
  change f.val.compTendsto π (base ▸ π.continuous.continuousAt) =
    g.val.compTendsto π (base ▸ π.continuous.continuousAt) at val
  revert val
  refine f.val.inductionOn₂ g.val (fun f g h => ?_)
  rw [Germ.coe_compTendsto,Germ.coe_compTendsto] at h
  apply Germ.coe_eq.mpr
  filter_upwards [tends.eventually (Germ.coe_eq.mp h)] with x hx
  change f (π (insert x)) = g (π (insert x)) at hx
  simpa only [retained] using hx

#print axioms independentCoefficientPullback_injective

end Hilbert16.CleanRoom.Retention
