import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.GraphGrowth
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Values and growth through a local inclusion of lifted functions

When every representative of one lifted function is, near each point of its domain, a representative of another with
the same tag, the first covers no more points at a tag than the second and has the same value there; and a bound of
the first derivatives of all representatives of the second at a point holds for those of the first.
Source: `04-calculus.tex:90–109,141–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {d : ℕ}

/-- A point covered at a tag by a lifted function included in another is covered by the other, with the same value.
Source: `04-calculus.tex:90–109,141–158`. -/
theorem liftedTag_of_inclusion {f g : LiftedFunction Tag d} (inc : LocalLiftedInclusion f g) {τ : Tag}
    {x : ComplexSpace d} (hx : x ∈ liftedTagDomain f τ) :
    x ∈ liftedTagDomain g τ ∧ liftedTagValue f τ x = liftedTagValue g τ x := by
  obtain ⟨r, hr, hxr⟩ := hx
  obtain ⟨W, s, -, xW, -, Wg, tag, eq⟩ := inc.represented r x hxr
  refine ⟨⟨s, tag.trans hr, Wg xW⟩, ?_⟩
  rw [liftedTagValue_actual f hr hxr, liftedTagValue_actual g (tag.trans hr) (Wg xW)]
  exact eq xW

/-- A representative of a lifted function included in another grows at a point wherever all representatives of the
other with its tag grow there. Source: `04-calculus.tex:110–127,197–213`. -/
theorem growthAt_of_inclusion {m k n : ℕ} {F : FlagSignature m k} {f g : LiftedFunction Tag (n + k)}
    (inc : LocalLiftedInclusion f g) {τ : Tag} {x : ComplexSpace (n + k)} {j : Fin m} {K c : ℝ}
    (grow : ∀ s : RepresentativeAt g τ x, GrowthAt F (g.value s.representative) x j K c)
    (r : RepresentativeAt f τ x) : GrowthAt F (f.value r.representative) x j K c := by
  obtain ⟨W, s, Wopen, xW, -, Wg, tag, eq⟩ := inc.represented r.representative x r.contains
  have g' := grow ⟨s, Wg xW, tag.trans r.same_lift⟩
  have e : f.value r.representative =ᶠ[𝓝 x] g.value s :=
    Filter.eventually_of_mem (Wopen.mem_nhds xW) fun y hy => eq hy
  have hd := e.fderiv_eq (𝕜 := ℝ)
  refine ⟨e.differentiableAt_iff.mpr g'.1, fun v ord late => ?_, fun v early => ?_⟩
  · rw [hd]
    exact g'.2.1 v ord late
  · rw [hd]
    exact g'.2.2 v early

#print axioms liftedTag_of_inclusion
#print axioms growthAt_of_inclusion

end Hilbert16.CleanRoom
