import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionAxisDisplacement
import Hilbert16.CleanRoom.Tools.PromotionTaylorStability
import Hilbert16.CleanRoom.TrackedRegime
/-! # Stability of the solved directional center

Two ordinary center points have zero next-to-top derivative. If
their retained independent arguments differ by a given power of the
width, bounded derivatives and the nonzero top directional derivative
force the same power estimate for the solved argument.
Source: `05-elimination.tex:719–748,439–493,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (Y : Endpoint source)
  {parent r : ℕ} {z : Fin Y.n} {x y : ℕ → Space (Y.n+Y.k)} {s t : ℕ → ℕ}

set_option maxHeartbeats 3200000 in
/-- The gap equation bounds the displacement of two possibly
perturbed zero-section centers, using their retained arguments. -/
theorem normalized_center_stability (direction : Y.NormalizedDirection parent z r) (large : 1 < r)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x y : ℕ → Space (Y.n+Y.k)} {s t : ℕ → ℕ},
      Tracks Y.anchors.point Y.b x s → Tracks Y.anchors.point Y.b y t →
      (∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain) →
      (∀ᶠ a in atTop, y a ∈ Y.field.core.realDomain) →
      (∀ᶠ a in atTop, y a ∈ frozenSlice id x a) →
      (∀ᶠ a in atTop, ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
        (Y.slots (Fin.last Y.d)).value (x a) = 0) →
      (∀ᶠ a in atTop, ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
        (Y.slots (Fin.last Y.d)).value (y a) = 0) →
      ∀ ρ : ℕ → ℝ, (∀ᶠ a in atTop, 0 < ρ a) → Tendsto ρ atTop (𝓝 0) →
      (∀ᶠ a in atTop, ∀ j, j ≠ Fin.castAdd Y.k z → dist (x a j) (y a j) ≤ A * ρ a) →
      ∀ᶠ a in atTop, dist (y a) (x a) ≤ K * ρ a := by
  obtain ⟨L,hL,jets⟩ := Y.jet_variation_on_tracking (Fin.last Y.d) r
  obtain ⟨M,hM,estimate⟩ := Y.normalized_axis_displacement direction large
  refine ⟨A+M*L*A+1,by positivity,?_⟩
  intro x y s t tx ty hx hy sameFree gapX gapY ρ positive lim off
  let j := Fin.castAdd Y.k z
  let v (a : ℕ) := Function.update (x a) j (y a j)
  let f := ambientJet (List.replicate (r-1) j) (Y.slots (Fin.last Y.d)).value
  have same (a : ℕ) (i : Fin (Y.n+Y.k)) (ne : i ≠ j) : v a i = x a i :=
    Function.update_of_ne ne _ _
  have dis : ∀ᶠ a in atTop, dist (v a) (y a) ≤ A * ρ a := by
    filter_upwards [off,positive] with a ha hp
    apply (dist_pi_le_iff (mul_nonneg hA hp.le)).mpr
    intro i
    by_cases eq : i = j
    · subst i
      rw [show v a j = y a j from Function.update_self _ _ _,dist_self]
      exact mul_nonneg hA hp.le
    · rw [same a i eq]
      exact ha i eq
  have fixed : ∀ᶠ a in atTop, v a ∈ frozenSlice id y a := by
    filter_upwards [sameFree] with a ha i
    rw [same a _ (by
      intro eq
      have val := congrArg Fin.val eq
      change Y.n+i.val = z.val at val
      omega)]
    exact (ha i).symm
  have nearY : Tendsto (fun a => v a-y a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using lim.const_mul A)
    exact dis.mono fun a ha => by rwa [dist_eq_norm] at ha
  have nearX : Tendsto (fun a => v a-x a) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases eq : i = j
    · subst i
      have conv := (tendsto_pi_nhds.mp ty.2.1 z).sub (tendsto_pi_nhds.mp tx.2.1 z)
      rw [sub_self] at conv
      refine conv.congr fun a => ?_
      change y a j - x a j = v a j - x a j
      rw [show v a j = y a j from Function.update_self _ _ _]
    · refine tendsto_const_nhds.congr fun a => ?_
      change (0 : ℝ) = v a i - x a i
      rw [same a i eq,sub_self]
  have variation := jets ty hy fixed nearY
  have gapV : ∀ᶠ a in atTop, |f (v a)| ≤ L * (A * ρ a) := by
    filter_upwards [variation,dis,gapY] with a ha hd hg
    have err := ha (List.replicate (r-1) j) (by simp)
    change |f (v a) - f (y a)| ≤ L * dist (v a) (y a) at err
    change f (y a) = 0 at hg
    rw [hg,sub_zero] at err
    exact err.trans (mul_le_mul_of_nonneg_left hd hL.le)
  have displacement := estimate tx hx
    (Eventually.of_forall fun a i hi => (same a i hi).symm) nearX (fun a => f (v a)) gapX
    (Eventually.of_forall fun _ => rfl)
  filter_upwards [displacement,dis,gapV,positive] with a ha hd hg hp
  calc
    dist (y a) (x a) ≤ dist (y a) (v a) + dist (v a) (x a) := dist_triangle _ _ _
    _ ≤ A*ρ a + M * (L * (A*ρ a)) := by
      rw [dist_comm (y a) (v a)]
      exact add_le_add hd (ha.trans (mul_le_mul_of_nonneg_left hg hM.le))
    _ ≤ (A+M*L*A+1)*ρ a := by nlinarith [hp.le]

#print axioms normalized_center_stability

end Hilbert16.CleanRoom.Endpoint
