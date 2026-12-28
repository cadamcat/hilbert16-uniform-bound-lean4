import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Analytic ordinary backgrounds on a saturated extension -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Each new dependent background is an analytic function of the ordinary coordinates near
 their limit.
 Source: 02-flags.tex:25–49,115–130,180–182; 04-calculus.tex:1107–1135. -/
def FlagSaturation.OrdinaryAddedBackgrounds {m k n : ℕ} {F : FlagSignature m k}
    {O : OrdinaryFlag F n} (S : FlagSaturation O) : Prop :=
  ∃ (U : Set (Space S.ordinaryCount)),
    IsOpen U ∧ S.flag.ordinaryLimit ∈ U ∧
    ∀ i, i ∉ Set.range S.oldNode → i ∉ Set.range S.signature.freeNode →
      ∃ f : Space S.ordinaryCount → ℝ, AnalyticOnNhd ℝ f U ∧
        ∀ y ∈ S.flag.chart, (fun j => y (Fin.castAdd S.scaleCount j)) ∈ U →
          S.flag.backgroundValue i y = f (fun j => y (Fin.castAdd S.scaleCount j))

/-- Analytic ordinary coordinate changes preserve ordinary added backgrounds when they
 preserve the chart.
 Source: 04-calculus.tex:1107–1135; 05-elimination.tex:254–260. -/
theorem ordinaryAddedBackgrounds_of_analyticPullback
    {m k n n' : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n} {O' : OrdinaryFlag F n'}
    (S : FlagSaturation O) (S' : FlagSaturation O')
    (hscale : S'.scaleCount = S.scaleCount)
    (hold : ∀ i : Fin S'.scaleCount,
      i ∉ Set.range S'.oldNode → (i.cast hscale) ∉ Set.range S.oldNode)
    (hdep : ∀ i : Fin S'.scaleCount,
      i ∉ Set.range S'.signature.freeNode → (i.cast hscale) ∉ Set.range S.signature.freeNode)
    (g : Space S'.ordinaryCount → Space S.ordinaryCount)
    {W : Set (Space S'.ordinaryCount)} (hW : IsOpen W)
    (hlim : S'.flag.ordinaryLimit ∈ W)
    (hg_an : AnalyticOnNhd ℝ g W)
    (hg_lim : g S'.flag.ordinaryLimit = S.flag.ordinaryLimit)
    (hchart_sub : ∀ y ∈ S'.flag.chart, (fun j => y (Fin.castAdd S'.scaleCount j)) ∈ W →
      Fin.append (g (fun j => y (Fin.castAdd S'.scaleCount j)))
        (fun l : Fin S.scaleCount => y (Fin.natAdd S'.ordinaryCount (l.cast hscale.symm))) ∈
          S.flag.chart)
    (hbg_eq : ∀ (i' : Fin S'.scaleCount) (y : Space (S'.ordinaryCount + S'.scaleCount)),
      y ∈ S'.flag.chart → (fun j => y (Fin.castAdd S'.scaleCount j)) ∈ W →
      S'.flag.backgroundValue i' y =
        S.flag.backgroundValue (i'.cast hscale)
          (Fin.append (g (fun j => y (Fin.castAdd S'.scaleCount j)))
            (fun l : Fin S.scaleCount => y (Fin.natAdd S'.ordinaryCount (l.cast hscale.symm)))))
    (hord : FlagSaturation.OrdinaryAddedBackgrounds S) :
    FlagSaturation.OrdinaryAddedBackgrounds S' := by
  obtain ⟨U, hU, hSlim, hSf⟩ := hord
  let U' : Set (Space S'.ordinaryCount) := W ∩ g ⁻¹' U
  refine ⟨U', hg_an.continuousOn.isOpen_inter_preimage hW hU,
    ⟨hlim, by simpa only [Set.mem_preimage, hg_lim] using hSlim⟩, ?_⟩
  intro i hi_old hi_free
  obtain ⟨f, hf_an, hf_eq⟩ := hSf (i.cast hscale) (hold i hi_old) (hdep i hi_free)
  refine ⟨f ∘ g, fun t ht => (hf_an (g t) ht.2).comp (hg_an t ht.1), ?_⟩
  intro y hy hyU'
  rw [hbg_eq i y hy hyU'.1]
  have hyS := hchart_sub y hy hyU'.1
  have hproj : (fun j : Fin S.ordinaryCount =>
      (Fin.append (g (fun j => y (Fin.castAdd S'.scaleCount j)))
        (fun l : Fin S.scaleCount => y (Fin.natAdd S'.ordinaryCount (l.cast hscale.symm))))
        (Fin.castAdd S.scaleCount j)) =
      g (fun j => y (Fin.castAdd S'.scaleCount j)) := by
    ext j
    simp only [Fin.append_left]
  rw [hf_eq _ hyS (by rw [hproj]; exact hyU'.2), hproj]
  rfl

end Hilbert16.Blueprint
