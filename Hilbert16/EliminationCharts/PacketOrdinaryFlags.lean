import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.OrdinaryPromotion
/-!
# Ordinary flags from actual packet anchors

Projecting the full scale tuple to its free nodes recovers the actual
independent packet inputs. Analytic real backgrounds therefore supply an
ordinary flag on an open chart retaining every old scale variable.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected free scale equals its actual independent real input.
Source: `04-calculus.tex:141–158`; `05-elimination.tex:100–135`. -/
theorem packet_real_free_scale (C : PacketCore Tag F n b)
    {x : Space (n + k)} (hx : x ∈ C.realDomain) (j : Fin k) :
    Real.exp (C.realLogarithm x hx (F.freeNode j)).value.re = x (Fin.natAdd n j) := by
  have h := (C.flag_identity true C.firstBand (C.realLift x) (fun i => (x i : ℂ))
    (C.realLogarithm x hx) (C.realBackground x hx)).1 j
  have hre := congrArg Complex.re h
  simpa only [Complex.exp_re, C.real_logarithm_values x hx (F.freeNode j),
    Real.cos_zero, mul_one, Complex.ofReal_re] using hre

/-- Recover independent packet inputs from ordinary and full scale inputs. -/
def packetFlagProjection (F : FlagSignature m k) (n : ℕ) :
    Space (n + m) →L[ℝ] Space (n + k) :=
  Hilbert16.FlagSequences.coordinatePullback (id : Fin n → Fin n) F.freeNode

theorem packetFlagProjection_append (t : Space n) (z : Space m) :
    packetFlagProjection F n (Fin.append t z) = Fin.append t (fun j => z (F.freeNode j)) := by
  simp [packetFlagProjection, Function.comp_def]

/-- At every original anchor, the projection recovers the entire original
tuple, not just its ordinary part. -/
theorem packetFlagProjection_anchor (C : PacketCore Tag F n b)
    (A : PacketRegimeWitness C) (q : ℕ) :
    packetFlagProjection F n
      (Fin.append (fun i => A.point q (Fin.castAdd k i)) (A.flag.scale q)) = A.point q := by
  rw [packetFlagProjection_append]
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simp only [Fin.append_right, A.flag_scale]
    exact packet_real_free_scale C (A.admissible q) j

/-- Actual packet anchors and analytic background functions construct the
ordinary flag needed for coordinate promotion. The chart retains all old
scale variables; its independent free-node projection is the original
packet room. Source: `02-flags.tex:25–49`; `05-elimination.tex:100–150`. -/
def packetOrdinaryFlag (C : PacketCore Tag F n b) (A : PacketRegimeWitness C) :
    OrdinaryFlag F n where
  sequence := A.flag
  ordinary := fun q i => A.point q (Fin.castAdd k i)
  ordinaryLimit := b
  ordinary_converges := A.ordinary_converges
  chart := (packetFlagProjection F n) ⁻¹' C.realDomain
  chart_open := C.realDomain_open.preimage (packetFlagProjection F n).continuous
  selected_inside := by
    intro q
    change packetFlagProjection F n _ ∈ C.realDomain
    rw [packetFlagProjection_anchor]
    exact A.admissible q
  backgroundValue := fun i x => C.realBackgroundFunction (packetFlagProjection F n x) i
  background_analytic := by
    intro i x hx
    exact ((ContinuousLinearMap.proj i : Space m →L[ℝ] ℝ).analyticAt _).comp
      ((C.realBackground_analytic _ hx).comp ((packetFlagProjection F n).analyticAt x))
  background_identity := by
    intro q i _
    rw [packetFlagProjection_anchor, A.flag_background q i]
    exact congrArg Complex.re (C.realBackground_identity _ (A.admissible q) i)

/-- The construction keeps the saturated physical flag exactly. -/
theorem packetOrdinaryFlag_saturated (C : PacketCore Tag F n b) (A : PacketRegimeWitness C) :
    Saturated (packetOrdinaryFlag C A).sequence := A.flag_saturated

/-- Reindex the actual anchor witness, preserving all original functions
and domains as well as the selected height comparisons. -/
def reindexPacketRegime (C : PacketCore Tag F n b) (A : PacketRegimeWitness C)
    (s : ℕ → ℕ) (hs : StrictMono s) : PacketRegimeWitness C where
  point := A.point ∘ s
  admissible := fun q => A.admissible (s q)
  ordinary_converges := A.ordinary_converges.comp hs.tendsto_atTop
  flag := A.flag.reindex s hs
  flag_saturated := A.flag_saturated.reindex s hs
  flag_scale := fun q i => A.flag_scale (s q) i
  flag_background := fun q i => A.flag_background (s q) i

/-- The ordinary flag construction commutes with the same exact subsequence. -/
theorem packetOrdinaryFlag_reindex (C : PacketCore Tag F n b) (A : PacketRegimeWitness C)
    (s : ℕ → ℕ) (hs : StrictMono s) :
    packetOrdinaryFlag C (reindexPacketRegime C A s hs) =
      Hilbert16.FlagSequences.restrictFlag (packetOrdinaryFlag C A) s hs := rfl

/-- A real sequence that is eventually nonzero has an increasing subsequence
with one fixed sign. Source: `05-elimination.tex:100–143`. -/
theorem signed_nonzero_subsequence (f : ℕ → ℝ) (hf : ∀ᶠ q in atTop, f q ≠ 0) :
    ∃ (sign : Bool) (s : ℕ → ℕ), StrictMono s ∧
      ∀ q, 0 < lateralSign sign * f (s q) := by
  have hor : ∀ᶠ q in atTop, 0 < f q ∨ f q < 0 :=
    hf.mono fun _ h => (lt_or_gt_of_ne h).symm
  rcases frequently_or_distrib.mp hor.frequently with hpos | hneg
  · obtain ⟨s, hs, h⟩ := extraction_of_frequently_atTop hpos
    exact ⟨true, s, hs, by simpa only [lateralSign, ite_true, one_mul] using h⟩
  · obtain ⟨s, hs, h⟩ := extraction_of_frequently_atTop hneg
    refine ⟨false, s, hs, fun q => ?_⟩
    simpa only [lateralSign, Bool.false_eq_true, ite_false, neg_mul, one_mul] using
      neg_pos.mpr (h q)

/-- All the signed ordinary-promotion inputs come from the actual packet
anchor sequence after one explicit increasing subsequence. -/
theorem packet_signed_promotion_inputs (C : PacketCore Tag F n b)
    (A : PacketRegimeWitness C) (i : Fin n) (hzero : b i = 0)
    (hne : ∀ᶠ q in atTop, A.point q (Fin.castAdd k i) ≠ 0) :
    ∃ (sign : Bool) (s : ℕ → ℕ) (hs : StrictMono s),
      let O := packetOrdinaryFlag C (reindexPacketRegime C A s hs)
      Saturated O.sequence ∧ Tendsto (fun q => O.ordinary q i) atTop (𝓝 0) ∧
        ∀ q, 0 < lateralSign sign * O.ordinary q i := by
  obtain ⟨sign, s, hs, hsign⟩ := signed_nonzero_subsequence
    (fun q => A.point q (Fin.castAdd k i)) hne
  have hlim := ((continuous_apply i).tendsto b).comp A.ordinary_converges
  rw [hzero] at hlim
  exact ⟨sign, s, hs, A.flag_saturated.reindex s hs,
    hlim.comp hs.tendsto_atTop, hsign⟩

/-- The ordinary promotion construction consumes actual packet
data, without an additional ordinary-flag or fixed-sign hypothesis.
The result is a sequence/flag extension; packet lifting is a further step.
Source: `05-elimination.tex:100–150`. -/
theorem packet_ordinary_promotion (C : PacketCore Tag F n b)
    (A : PacketRegimeWitness C) (i : Fin n) (hzero : b i = 0)
    (hne : ∀ᶠ q in atTop, A.point q (Fin.castAdd k i) ≠ 0) :
    ∃ (sign : Bool) (s : ℕ → ℕ) (hs : StrictMono s),
      Nonempty (OrdinaryPromotion (packetOrdinaryFlag C (reindexPacketRegime C A s hs)) i sign) := by
  obtain ⟨sign, s, hs, hsat, hlim, hsign⟩ :=
    packet_signed_promotion_inputs C A i hzero hne
  exact ⟨sign, s, hs, Packages.flag_ordinary_promotion_proof _ hsat i sign hlim hsign⟩

#print axioms packet_real_free_scale
#print axioms packetFlagProjection_append
#print axioms packetFlagProjection_anchor
#print axioms packetOrdinaryFlag
#print axioms packetOrdinaryFlag_saturated
#print axioms reindexPacketRegime
#print axioms packetOrdinaryFlag_reindex
#print axioms signed_nonzero_subsequence
#print axioms packet_signed_promotion_inputs
#print axioms packet_ordinary_promotion

end Hilbert16.EliminationCharts
