import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # Exponential probe targets along an arbitrary chart regime -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

open private exists_recomputedFlag_saturated
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

/-- Replace the ordinary coordinates of every regime point by the fixed
ordinary target, keeping its free coordinates and recomputing its flag. -/
theorem initialProbeTargets_along
    (Reg : PacketRegimeWitness (initialChartCore C hm E V hV hVsub)) {R : PacketRequest m n k b} (t : Space n)
    (ht_ord : t ∈ (initialChartCore C hm E V hV hVsub).ordinaryDomain)
    (ht_small : (fun j => (t j : ℂ)) ∈ R.ordinary.smaller) :
    ∃ T₀ : PacketTargets (initialChartCore C hm E V hV hVsub) R,
      (∀ q j, T₀.point q (Fin.castAdd k j) = t j) ∧
      (∀ q l, T₀.point q (Fin.natAdd n l) = Reg.point q (Fin.natAdd n l)) := by
  have htC : t ∈ C.ordinaryDomain :=
    E.ball_inside (Metric.ball_subset_closedBall ht_ord)
  let F_seq : ℕ → Space k := fun q l => Reg.point q (Fin.natAdd n l)
  have hF_X : ∀ q, F_seq q ∈ (initialChartCore C hm E V hV hVsub).freeDomain := by
    intro q
    exact (((initialChartCore C hm E V hV hVsub).real_domain_product (Reg.point q)).mp (Reg.admissible q)).2
  have hF_C : ∀ q, F_seq q ∈ C.freeDomain :=
    fun q => hVsub (hF_X q)
  let point₀ : ℕ → Space (n + k) := fun q => Fin.append t (F_seq q)
  have hpoint₀_ord : ∀ q, (fun j => point₀ q (Fin.castAdd k j)) = t := by
    intro q; funext j; exact Fin.append_left t (F_seq q) j
  have hpoint₀_free : ∀ q, (fun l => point₀ q (Fin.natAdd n l)) = F_seq q := by
    intro q; funext l; exact Fin.append_right t (F_seq q) l
  have hpoint₀_adm : ∀ q, point₀ q ∈ (initialChartCore C hm E V hV hVsub).realDomain := by
    intro q
    rw [(initialChartCore C hm E V hV hVsub).real_domain_product, hpoint₀_ord, hpoint₀_free]
    exact ⟨ht_ord, hF_X q⟩
  let A_ref : FlagSequence F := Reg.flag
  have hA_ref : Saturated A_ref := Reg.flag_saturated
  have hB_ref : ∀ q i, |A_ref.background q i| ≤ C.backgroundBound := by
    intro q i
    change |Reg.flag.background q i| ≤ C.backgroundBound
    rw [Reg.flag_background, (initialChartCore C hm E V hV hVsub).realBackground_identity (Reg.point q)
      (Reg.admissible q) i]
    change |C.background (fun j => Reg.point q (Fin.castAdd k j)) i| ≤ C.backgroundBound
    have hOrd : (fun j => Reg.point q (Fin.castAdd k j)) ∈ C.ordinaryDomain :=
      E.ball_inside (Metric.ball_subset_closedBall
        (((initialChartCore C hm E V hV hVsub).real_domain_product (Reg.point q)).mp (Reg.admissible q) |>.1))
    have hnorm := C.background_bounded _ hOrd
    have hi := norm_le_pi_norm (C.background (fun j => Reg.point q (Fin.castAdd k j))) i
    rw [Real.norm_eq_abs] at hi
    exact hi.trans hnorm
  have href_decomp : ∀ q, Reg.point q =
      Fin.append (fun j => Reg.point q (Fin.castAdd k j)) (F_seq q) := by
    intro q
    funext r
    refine Fin.addCases (fun j => ?_) (fun l => ?_) r
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  obtain ⟨A', hA'_sat, hA'_sc, hA'_bg⟩ := exists_recomputedFlag_saturated A_ref hA_ref
    C.backgroundBound hB_ref (fun q => C.scale (point₀ q)) (C.background t)
    (fun q i => C.positive t htC (F_seq q) (hF_C q) i)
    (fun q l => by
      change C.scale (Fin.append t (F_seq q)) (F.freeNode l) =
        Reg.flag.scale q (F.freeNode l)
      rw [C.free_identity t htC (F_seq q) (hF_C q) l]
      have hfree : Reg.flag.scale q (F.freeNode l) = F_seq q l := by
        rw [Reg.flag_scale, ← (initialChartCore C hm E V hV hVsub).realScale_identity (Reg.point q) (Reg.admissible q)]
        change C.scale (Reg.point q) (F.freeNode l) = F_seq q l
        rw [href_decomp q]
        have hOrd : (fun j => Reg.point q (Fin.castAdd k j)) ∈ C.ordinaryDomain :=
          E.ball_inside (Metric.ball_subset_closedBall
            (((initialChartCore C hm E V hV hVsub).real_domain_product (Reg.point q)).mp (Reg.admissible q) |>.1))
        exact C.free_identity _ hOrd _ (hF_C q) l
      exact hfree.symm)
    (fun q i hi => C.dependency t htC (F_seq q) (hF_C q) i hi)
  refine ⟨{
    firstBand := (initialChartCore C hm E V hV hVsub).firstBand
    firstBand_zero := (initialChartCore C hm E V hV hVsub).firstBand_zero
    point := point₀
    point_admissible := hpoint₀_adm
    lift := fun q => (initialChartCore C hm E V hV hVsub).realLift (point₀ q)
    lift_real := fun _ => rfl
    central := fun q => (initialChartCore C hm E V hV hVsub).realCentral (point₀ q) (hpoint₀_adm q)
    logarithm := fun q i => (initialChartCore C hm E V hV hVsub).realLogarithm (point₀ q) (hpoint₀_adm q) i
    background := fun q i => (initialChartCore C hm E V hV hVsub).realBackground (point₀ q) (hpoint₀_adm q) i
    logarithm_real := fun q i => (initialChartCore C hm E V hV hVsub).real_logarithm_values (point₀ q) (hpoint₀_adm q) i
    background_real := fun q i => (initialChartCore C hm E V hV hVsub).real_background_values (point₀ q) (hpoint₀_adm q) i
    ordinary_range := fun q => by simp only [point₀, Fin.append_left]; exact ht_small
    flag := A'
    flag_saturated := hA'_sat
    flag_scale := fun q i => by
      rw [hA'_sc]
      exact (initialChartCore C hm E V hV hVsub).realScale_identity (point₀ q) (hpoint₀_adm q) i
    flag_background := fun q i => by
      rw [hA'_bg]
      have h := (initialChartCore C hm E V hV hVsub).realBackground_identity (point₀ q) (hpoint₀_adm q) i
      change C.background t i = ((initialChartCore C hm E V hV hVsub).realBackground (point₀ q) (hpoint₀_adm q) i).value.re
      rw [h]
      change C.background t i = ((C.background (fun j => point₀ q (Fin.castAdd k j)) i : ℝ) : ℂ).re
      rw [Complex.ofReal_re, hpoint₀_ord] },
    ?_, ?_⟩
  · intro q j
    exact Fin.append_left t (F_seq q) j
  · intro q l
    exact Fin.append_right t (F_seq q) l


end Hilbert16.TerminalAtlas.InitialChartData
