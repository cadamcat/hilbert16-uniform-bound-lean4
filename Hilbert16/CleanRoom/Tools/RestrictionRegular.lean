import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.ThicknessMap
import Hilbert16.CleanRoom.ThicknessSample
import Hilbert16.CleanRoom.Tools.RestrictionEquation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The single regular equation for the old ordinary coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A nonzero scalar derivative in one independent unknown supplies
the square regularity test for that unknown. -/
theorem Stage.regular_scalar {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k}
    {b : Space n} {u : Space 1}
    (Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u))
    (i : Fin (d + 1)) (g : Space (n + 1) → ℝ)
    (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (zero : g (Fin.append b u) = 0)
    (nonzero : fderiv ℝ (fun x : Space 1 => g (Fin.append b x)) u (fun _ => 1) ≠ 0) :
    Stage.Regular Y (fun _ : Fin 1 => i) := by
  let L : ℝ →L[ℝ] Space 1 := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
  let G := fun x => L (g x)
  have han : AnalyticAt ℝ G (Fin.append b u) := (L.analyticAt _).comp an
  have coeff' : ∀ j : Fin 1, ∀ sign,
      ComplexOrdinaryGerm.ofFun (fun y => (G y j : ℂ))
        (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp
          (((ContinuousLinearMap.proj j : Space 1 →L[ℝ] ℝ).analyticAt _).comp han)) =
        ((Y i).core.tree.array sign).coeff 0 := by
    intro j sign
    exact (coeff sign).symm
  refine ⟨G,han,coeff', ?_, ?_⟩
  · funext j
    exact zero
  have app : AnalyticAt ℝ (fun x : Space 1 => Fin.append b x) u := by
    apply analyticAt_pi_iff.mpr
    intro j
    induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact analyticAt_const
    | right j => simp only [Fin.append_right]; exact (ContinuousLinearMap.proj j : Space 1 →L[ℝ] ℝ).analyticAt _
  let f := fun x : Space 1 => g (Fin.append b x)
  have hf : AnalyticAt ℝ f u := an.comp app
  let D := fderiv ℝ f u
  have derivative : fderiv ℝ (fun x : Space 1 => G (Fin.append b x)) u = L.comp D :=
    (L.hasFDerivAt.comp u hf.differentiableAt.hasFDerivAt).fderiv
  rw [derivative]
  have read (x : Space 1) (j : Fin 1) : (L.comp D) x j = x 0 * D (fun _ => 1) := by
    change D x = _
    have repr : x = x 0 • (fun _ : Fin 1 => (1 : ℝ)) := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      simp
    rw [repr, map_smul]
    simp
  constructor
  · intro x y he
    have eq := congrFun he 0
    rw [read, read] at eq
    have val := mul_right_cancel₀ nonzero eq
    funext j
    simpa only [Subsingleton.elim j (0 : Fin 1)] using val
  · intro y
    refine ⟨fun _ => y 0 / D (fun _ => 1), ?_⟩
    funext j
    rw [read, div_mul_cancel₀ _ nonzero, Subsingleton.elim j (0 : Fin 1)]

namespace Replacement

theorem swap_append_RestrictionRegular {n : ℕ} (b : Space n) (u v : Space 1) :
    swap n (Fin.append (m := n+1) (n := 1) (Fin.append b u) v) =
      Fin.append (m := n+1) (n := 1) (Fin.append b v) u := by
  funext j
  rw [swap_apply]
  induction j using Fin.lastCases with
  | last =>
    rw [Equiv.swap_apply_left]
    rw [show (Fin.last (n + 1) : Fin (n + 1 + 1)) = Fin.natAdd (n + 1) (0 : Fin 1) from rfl,
      Fin.append_right, show ((Fin.last n).castSucc : Fin (n + 1 + 1)) =
        Fin.castAdd 1 (Fin.natAdd n (0 : Fin 1)) from rfl, Fin.append_left, Fin.append_right]
  | cast j =>
    induction j using Fin.lastCases with
    | last =>
      rw [Equiv.swap_apply_right]
      rw [show ((Fin.last n).castSucc : Fin (n + 1 + 1)) =
        Fin.castAdd 1 (Fin.natAdd n (0 : Fin 1)) from rfl, Fin.append_left, Fin.append_right,
        show (Fin.last (n + 1) : Fin (n + 1 + 1)) = Fin.natAdd (n + 1) (0 : Fin 1) from rfl,
        Fin.append_right]
    | cast j =>
      have ne₁ : (j.castSucc.castSucc : Fin (n + 2)) ≠ Fin.last (n + 1) := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.coe_castSucc, Fin.val_last] at this
        omega
      have ne₂ : (j.castSucc.castSucc : Fin (n + 2)) ≠ (Fin.last n).castSucc := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.coe_castSucc, Fin.val_last] at this
        omega
      rw [Equiv.swap_apply_of_ne_of_ne ne₁ ne₂]
      rw [show (j.castSucc.castSucc : Fin (n + 1 + 1)) = Fin.castAdd 1 (Fin.castAdd 1 j) from rfl,
        Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]

/-- Pulling a swapped ordinary input back and forgetting the fresh
entry returns the original tuple, including the unknown. -/
theorem regular_swap_project {n : ℕ} (b : Space n) (u v x : Space 1) :
    passiveOrdinaryProjection (n + 1) 1
      (affineOrdinaryMap (Fin.append (Fin.append b u) v)
        (Fin.append (Fin.append b v) u) (swap n) (Fin.append (Fin.append b v) x)) =
      Fin.append b x := by
  rw [affineOrdinaryMap, swap_append_RestrictionRegular, swap_append_RestrictionRegular]
  simp only [sub_self, zero_add]
  funext j
  simp [passiveOrdinaryProjection, coordinateSelector_apply]

end Replacement

#print axioms Stage.regular_scalar
#print axioms Replacement.regular_swap_project

end Hilbert16.CleanRoom
