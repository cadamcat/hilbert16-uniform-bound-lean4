import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
/-! # The regime witness of a passively extended core -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

/-- The old regime points with the passive inputs inserted at `r` form a
regime witness of the passive extension whose points project to the old ones:
the new point has ordinary block `Fin.append (old ordinary block) r` and the old
free block; admissible since the real domain is the preimage of the old one;
its ordinary blocks converge to `Fin.append b r`; the flag is the old flag
(the real logarithms and backgrounds of the extended core are the old ones at
the projected point, `passiveRepresentativeAt_value`).
Source: 03-separation.tex:78–86; 04-calculus.tex:34–42,1089–1144. -/
theorem passiveRegime_exists {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q) :
    ∃ G : PacketRegimeWitness (passiveCore P q r),
      ∀ a, passiveInputProjection (𝕜 := ℝ) n q k (G.point a) = P.data.regime.point a := by
  let point : ℕ → Space ((n + q) + k) := fun a =>
    Fin.append
      (Fin.append (fun j : Fin n => P.data.regime.point a (Fin.castAdd k j)) r)
      (fun j : Fin k => P.data.regime.point a (Fin.natAdd n j))
  have hprojection (a : ℕ) :
      passiveInputProjection (𝕜 := ℝ) n q k (point a) = P.data.regime.point a := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro j
      simp [point, passiveInputProjection_ordinary]
    · intro j
      simp [point, passiveInputProjection_free]
  have hprojectedAdmissible (a : ℕ) :
      passiveInputProjection (𝕜 := ℝ) n q k (point a) ∈ P.core.realDomain := by
    rw [hprojection]
    exact P.data.regime.admissible a
  have hprojectedPoint (a : ℕ) :
      (⟨passiveInputProjection (𝕜 := ℝ) n q k (point a), hprojectedAdmissible a⟩ :
          {x : Space (n + k) // x ∈ P.core.realDomain}) =
        ⟨P.data.regime.point a, P.data.regime.admissible a⟩ := by
    apply Subtype.ext
    exact hprojection a
  refine ⟨{
    point := point
    admissible := ?_
    ordinary_converges := ?_
    flag := P.data.regime.flag
    flag_saturated := P.data.regime.flag_saturated
    flag_scale := ?_
    flag_background := ?_
  }, hprojection⟩
  · intro a
    change passiveInputProjection (𝕜 := ℝ) n q k (point a) ∈ P.core.realDomain
    rw [hprojection]
    exact P.data.regime.admissible a
  · apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro j
      simpa [point] using
        (tendsto_pi_nhds.mp P.data.regime.ordinary_converges j)
    · intro j
      simpa [point] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => r j) atTop (𝓝 (r j)))
  · intro a i
    have hlogarithm :
        (P.core.realLogarithm (passiveInputProjection (𝕜 := ℝ) n q k (point a))
          (hprojectedAdmissible a) i).value.re =
          (P.core.realLogarithm (P.data.regime.point a)
            (P.data.regime.admissible a) i).value.re := by
      exact congrArg
        (fun x : {x : Space (n + k) // x ∈ P.core.realDomain} =>
          (P.core.realLogarithm x.val x.property i).value.re) (hprojectedPoint a)
    change P.data.regime.flag.scale a i =
      Real.exp ((passiveRepresentativeAt
        (P.core.realLogarithm (passiveInputProjection (𝕜 := ℝ) n q k (point a))
          (hprojectedAdmissible a) i)).value.re)
    rw [passiveRepresentativeAt_value, hlogarithm]
    exact P.data.regime.flag_scale a i
  · intro a i
    have hbackground :
        (P.core.realBackground (passiveInputProjection (𝕜 := ℝ) n q k (point a))
          (hprojectedAdmissible a) i).value.re =
          (P.core.realBackground (P.data.regime.point a)
            (P.data.regime.admissible a) i).value.re := by
      exact congrArg
        (fun x : {x : Space (n + k) // x ∈ P.core.realDomain} =>
          (P.core.realBackground x.val x.property i).value.re) (hprojectedPoint a)
    change P.data.regime.flag.background a i =
      (passiveRepresentativeAt
        (P.core.realBackground (passiveInputProjection (𝕜 := ℝ) n q k (point a))
          (hprojectedAdmissible a) i)).value.re
    rw [passiveRepresentativeAt_value, hbackground]
    exact P.data.regime.flag_background a i

end Hilbert16.OrdinaryPacketPackages
