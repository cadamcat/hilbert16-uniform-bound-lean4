import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RealScaleVariation
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.VariationSaturation
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Actual targets after bounded ordinary input changes -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual bounded background vectors have a convergent
subsequence, without imposing convergence of the ordinary inputs. -/
theorem exists_real_background_subsequence (C : PacketCore Tag F n b)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain) :
    ∃ (β : Space m) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun q => C.realBackgroundFunction (x (σ q))) atTop (𝓝 β) := by
  obtain ⟨M, hM, hbound⟩ := C.real_background_bounded
  have hnorm : ∀ q, ‖C.realBackgroundFunction (x q)‖ ≤ M := by
    intro q
    apply (pi_norm_le_iff_of_nonneg hM.le).mpr
    intro i
    have h := hbound (x q) (hx q) i
    simpa only [C.realBackground_identity (x q) (hx q) i, Complex.norm_real] using h
  have hmem : ∀ q, C.realBackgroundFunction (x q) ∈ Metric.closedBall 0 M := by
    intro q
    simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm q
  obtain ⟨β, _, σ, hσ, hβ⟩ := (isCompact_closedBall (0 : Space m) M).tendsto_subseq hmem
  exact ⟨β, σ, hσ, hβ⟩

/-- Select actual real representatives at changed points. The flag uses
the new dependent scale values and backgrounds at those same points. -/
def realTargetsOfFixedFree (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (S : FlagSequence F) (hS : Saturated S)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hfree : ∀ q l, x q (Fin.natAdd n l) = S.scale q (F.freeNode l))
    (hrange : ∀ q, (fun j => (x q (Fin.castAdd k j) : ℂ)) ∈ R.ordinary.smaller)
    (β : Space m)
    (hβ : Tendsto (fun q => C.realBackgroundFunction (x q)) atTop (𝓝 β)) :
    PacketTargets C R where
  firstBand := C.firstBand
  firstBand_zero := C.firstBand_zero
  point := x
  point_admissible := hx
  lift q := C.realLift (x q)
  lift_real := fun _ => rfl
  central q := C.realCentral (x q) (hx q)
  logarithm q := C.realLogarithm (x q) (hx q)
  background q := C.realBackground (x q) (hx q)
  logarithm_real q := C.real_logarithm_values (x q) (hx q)
  background_real q := C.real_background_values (x q) (hx q)
  ordinary_range := hrange
  flag := fixedFreeRealFlag C S hS x hx hfree β hβ
  flag_saturated := fixedFreeRealFlag_saturated C S hS x hx hfree β hβ
  flag_scale q := C.realScale_identity (x q) (hx q)
  flag_background q i := by
    rw [C.realBackground_identity (x q) (hx q) i, Complex.ofReal_re]
    rfl

/-- Every admissible changed-point sequence retaining the selected free
values has an actual target subsequence for its requested ordinary room. -/
theorem exists_targets_of_fixed_free (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) (S : FlagSequence F) (hS : Saturated S)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hfree : ∀ q l, x q (Fin.natAdd n l) = S.scale q (F.freeNode l))
    (hrange : ∀ q, (fun j => (x q (Fin.castAdd k j) : ℂ)) ∈ R.ordinary.smaller) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ T : PacketTargets C R,
      T.point = x ∘ σ := by
  obtain ⟨β, σ, hσ, hβ⟩ := exists_real_background_subsequence C x hx
  refine ⟨σ, hσ, ?_⟩
  let S' := S.reindex σ hσ
  have hfree' : ∀ q l, (x ∘ σ) q (Fin.natAdd n l) = S'.scale q (F.freeNode l) :=
    fun q l => hfree (σ q) l
  exact ⟨realTargetsOfFixedFree C R S' (hS.reindex σ hσ) (x ∘ σ)
    (fun q => hx (σ q)) hfree' (fun q => hrange (σ q)) β hβ, rfl⟩

/-- Arbitrary ordinary replacements in the original product room can be
tested along an exact subsequence retaining the original free inputs. -/
theorem exists_changed_ordinary_targets {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (T : PacketTargets C R)
    (O : PacketRequest m n k b) (t : ℕ → Space n)
    (ht : ∀ q, t q ∈ C.ordinaryDomain)
    (hrange : ∀ q, (fun j => (t q j : ℂ)) ∈ O.ordinary.smaller) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ U : PacketTargets C O,
      U.point = fun q => Fin.append (t (σ q)) (packetFreeInput (T.point (σ q))) := by
  apply exists_targets_of_fixed_free C O T.flag T.flag_saturated
    (fun q => Fin.append (t q) (packetFreeInput (T.point q)))
    (changed_ordinary_mem T t ht)
  · intro q l
    simpa only [Fin.append_right, packetFreeInput] using T.point_natAdd_eq_scale q l
  · intro q
    simpa only [Fin.append_left] using hrange q

end Hilbert16.AnalyticOperations
