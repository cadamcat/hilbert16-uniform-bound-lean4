import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Context
/-!
# Free paths restricted to a later start

A free path whose rooms start at a later point is restricted to start there.
Everything except the start is kept, so band determinations, angular
geometries with a later common start, path estimates and retained chart paths
carry over unchanged.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- The free path `P` with its start moved to `s` before the anchor. -/
def FreePath.withStart (P : FreePath F) (s : ℝ) (hs : P.start ≤ s) (hsa : s < P.anchor) :
    FreePath F :=
  { P with
    start := s
    ray := fun u hu => P.ray u (lt_of_le_of_lt hs hu)
    anchor_after_start := hsa
    freeLog_real := fun u hu => P.freeLog_real u (lt_of_le_of_lt hs hu)
    free_agreement := fun i u hu => P.free_agreement i u (lt_of_le_of_lt hs hu)
    dependent_agreement := fun i u hu => P.dependent_agreement i u (lt_of_le_of_lt hs hu)
    smallest_log := fun u hu => P.smallest_log u (lt_of_le_of_lt hs hu) }

variable {P : FreePath F} {s : ℝ} {hs : P.start ≤ s} {hsa : s < P.anchor}

/-- A band determination of `P` is one of `P` with a later start. -/
def BandDetermination.withStart (D : BandDetermination P) (hs : P.start ≤ s)
    (hsa : s < P.anchor) : BandDetermination (FreePath.withStart P s hs hsa) :=
  { D with free_identity := D.free_identity }

/-- An angular geometry whose common start is after `s` is one of `P` started at `s`. -/
def AngularGeometry.withStart (G : AngularGeometry P) (hs : P.start ≤ s) (hsa : s < P.anchor)
    (hsG : s ≤ G.commonStart) : AngularGeometry (FreePath.withStart P s hs hsa) :=
  { G with
    path_start := hsG
    determination := fun sign j => BandDetermination.withStart (G.determination sign j) hs hsa
    domain_inside := G.domain_inside
    path_domain := G.path_domain }

/-- Path estimates from a start after `s` are path estimates of `P` started at `s`. -/
def PathEstimates.withStart {D : Bool → Fin m → BandDetermination P} {N : ℕ} {w S : ℝ}
    (H : PathEstimates P D N w S) (hs : P.start ≤ s) (hsa : s < P.anchor) :
    PathEstimates (FreePath.withStart P s hs hsa) (fun sign j => BandDetermination.withStart (D sign j) hs hsa) N w S :=
  { H with }

section Chart

variable {a n : ℕ} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The chart determination of the restricted path is the restricted chart
determination. -/
theorem chartDetermination_withStart (E : FlagChartExtension C) (f : ℂ → ComplexSpace n)
    (U : Set ℂ) (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) :
    chartDetermination E (FreePath.withStart P s hs hsa) f U hU hf =
      BandDetermination.withStart (chartDetermination E P f U hU hf) hs hsa := rfl

/-- A retained chart path stays retained when its start is moved. -/
def ChartPathContext.withStart {E : FlagChartExtension C} {f : ℂ → ComplexSpace n}
    (Cx : ChartPathContext E P f) (hs : P.start ≤ s) (hsa : s < P.anchor) :
    ChartPathContext E (FreePath.withStart P s hs hsa) f :=
  { Cx with
    estimates := fun N S₀ => by
      obtain ⟨S, hS, ⟨H⟩⟩ := Cx.estimates N S₀
      exact ⟨S, hS, ⟨PathEstimates.withStart H hs hsa⟩⟩
    backgrounds := Cx.backgrounds
    smallest_free := Cx.smallest_free }

end Chart

end Hilbert16.OneRateLayers.PathSupply
