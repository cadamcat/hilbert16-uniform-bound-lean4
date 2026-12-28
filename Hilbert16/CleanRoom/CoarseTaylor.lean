import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterExpansion
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PromotedExit
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ThicknessSmall
import Hilbert16.EliminationCenterPackages.Pending.TaylorBound
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The real field estimate at a pending thickness -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.EliminationCenterPackages
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (Y : Endpoint source) (i : Fin (Y.d+1))

/-- The center tolerance and the thickness exponent can be fixed
using only the field tolerance and the fixed common multiple.
All derivatives and the center sum use this same old scalar.
Source: `05-elimination.tex:733–743,878–909`. -/
theorem coarse_taylor (j : Fin Y.n) {p l : ℕ} (hp : 1 < p)
    (multiple : ∀ a, 1 ≤ a → a ≤ p → a ∣ l) (positive : 0 < l)
    (M : ℕ) (x : Space (Y.n+Y.k)) (h : ℝ) {r c K L B : ℝ}
    (pos : 0 < r) (le : r ≤ 1) (margin : 0 < c) (nonneg : 0 ≤ L)
    (segment : ∀ t ∈ uIcc (0 : ℝ) h,
      coordinateLine (Fin.castAdd Y.k j) x 1 t ∈ (Y.slots i).core.realDomain)
    (high : ∀ t ∈ uIcc (0 : ℝ) h, |ambientJet (List.replicate (p+1) (Fin.castAdd Y.k j))
      (Y.slots i).value (coordinateLine (Fin.castAdd Y.k j) x 1 t)| ≤ B)
    (first : ∀ t ∈ uIcc (0 : ℝ) h, |ambientJet [Fin.castAdd Y.k j] (Y.slots i).value
      (coordinateLine (Fin.castAdd Y.k j) x 1 t)| ≤ L)
    (gap : ambientJet (List.replicate (p-1) (Fin.castAdd Y.k j)) (Y.slots i).value x = 0)
    (regular : c ≤ |ambientJet (List.replicate p (Fin.castAdd Y.k j)) (Y.slots i).value x|)
    (center : Y.history.value ((PacketFormula.base i).centerSum j p l (p-1)) x ≤
      r ^ ((M+1)*(2*l)))
    (width : |ambientJet (List.replicate (p-1) (Fin.castAdd Y.k j)) (Y.slots i).value
      (coordinateLine (Fin.castAdd Y.k j) x 1 h)| ≤ K * r ^ (M+1))
    (small : 2 * B * |h| ≤ c) (slack : (1 + L * (2 * K / c)) * r ≤ 1) :
    |(Y.slots i).value (coordinateLine (Fin.castAdd Y.k j) x 1 h)| ≤ r ^ M := by
  let f : PacketFormula (Y.d+1) Y.n Y.m Y.k := .base i
  have lower : |(Y.slots i).value x| ≤ r ^ (M+1) := by
    have est := f.derivative_le_of_coarse j (inputs := fun v => (Y.slots v).value)
      (scales := Y.field.scale) multiple positive 0 (by omega) x pos.le (M+1) center
    exact est.trans (pow_le_pow_of_le_one pos.le le (Nat.le_mul_of_pos_right _ (by omega)))
  let line := coordinateLine (Fin.castAdd Y.k j) x 1
  let V := line ⁻¹' (Y.slots i).core.realDomain
  let G := (Y.slots i).value ∘ line
  have along (t : ℝ) : AnalyticAt ℝ line t := by unfold line coordinateLine; fun_prop
  have op : IsOpen V := (Y.slots i).core.realDomain_open.preimage
    (continuous_iff_continuousAt.mpr fun t => (along t).continuousAt)
  have analytic : AnalyticOnNhd ℝ G V :=
    fun t ht => ((Y.slots i).analytic _ ht).comp (along t)
  have same (a : ℕ) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) h) :
      iteratedDeriv a G t = ambientJet (List.replicate a (Fin.castAdd Y.k j))
        (Y.slots i).value (line t) :=
    VisibleCenter.line_derivative _ _ _ _ _ ((Y.slots i).analytic _ (segment t ht))
  have start (a : ℕ) : iteratedDeriv a G 0 =
      ambientJet (List.replicate a (Fin.castAdd Y.k j)) (Y.slots i).value x := by
    simpa only [line,coordinateLine,zero_smul,add_zero] using same a 0 left_mem_uIcc
  have inside : uIcc (0 : ℝ) h ⊆ V := fun t ht => segment t ht
  have linear := VisibleCenter.derivative_remainder op analytic hp inside
    ((start _).trans gap) (K := B) (fun t ht => (same _ _ ht).symm ▸ high t ht)
  rw [same _ _ right_mem_uIcc,start,sub_zero] at linear
  have change := taylor_bound_uIcc op analytic 0 inside (K := L) (by
    intro t ht
    rw [same _ _ ht]
    exact first t ht)
  have estimate : |G h - (Y.slots i).value x| ≤ L * |h| := by
    simpa [G,line,coordinateLine] using change
  exact thickness_bound M pos margin regular nonneg small linear lower estimate width slack

#print axioms coarse_taylor

end Hilbert16.CleanRoom.Endpoint
