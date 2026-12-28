import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.LiftedSourceRepresentative
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaScope
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OutputEstimatesPendingRooms
/-! # Taylor source atoms retain their original evaluated defects -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Set Filter
open scoped Topology

private theorem ambientSourceDefect_congr_of_eqOn {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set (ComplexSpace d)}
    {f g : ComplexSpace d → ℂ} (hU : IsOpen U) (heq : Set.EqOn f g U)
    {input : V → ComplexSpace d} {x : V} (hx : input x ∈ U)
    (hinput : ContinuousAt input x) (vIm vRe : V)
    (word : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect vIm vRe input x f word =
      ambientSourceDefect vIm vRe input x g word := by
  have hjet : ∀ y ∈ U,
      complexIndependentJet word f y = complexIndependentJet word g y := by
    intro y hy
    have hfg : f =ᶠ[𝓝 y] g := by
      filter_upwards [hU.mem_nhds hy] with y' hy'
      exact heq hy'
    exact (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hfg word).self_of_nhds
  have hcomp :
      (fun y => complexIndependentJet word f (input y)) =ᶠ[𝓝 x]
        fun y => complexIndependentJet word g (input y) := by
    filter_upwards [hinput.preimage_mem_nhds (hU.mem_nhds hx)] with y hy
    exact hjet (input y) hy
  simp only [ambientSourceDefect]
  rw [hcomp.fderiv_eq]

/-- The source atoms are backgrounds or listed background raws. Their evaluation
lifts are the original band lift. Apply the representative source identity on
the open band, then use the certificate's ambient germ equality. Band-wide
atom-domain admission is explicit; pointwise admission would not suffice for
a path derivative. The original requested source bounds supply that admission.
Source: 04-calculus.tex:95–109,315–354,356–367,407–452. -/
theorem taylorSourceRealization_atomDefects {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (S : TaylorRoom C sign band terms)
    (V : TaylorSourceRealization S) (hlift : S.room.lift = E.lift sign band)
    {z : ℂ} (hdomains : ∀ a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms,
      z ∈ a.domain E)
    (hz : z ∈ (T.geometry.room sign band).domain) (hS : T.input z ∈ S.domain) :
    ∀ a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms,
      ∀ (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)),
        evaluatedAmbientSourceDefect T.input z (V.valuation a) word direction =
          liftedDefect (a.evaluation E) word direction z := by
  let source := T.ordinary.domain ∩ T.path.domain
  have hsource : z ∈ source :=
    ⟨(T.room_ordinary_range hz).1, T.geometry.path_domain sign band hz⟩
  have hsourceOpen : IsOpen source := T.ordinary.domain_open.inter T.path.domain_open
  have ho : ContinuousOn T.ordinary.value source :=
    T.ordinary.holomorphic.continuousOn.mono inter_subset_left
  have hf : ContinuousOn T.path.freeLog source :=
    T.path.freeLog_analytic.continuousOn.mono inter_subset_right
  have hinputOn : ContinuousOn T.input source := by
    apply continuousOn_pi.mpr
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa only [PacketTest.input, Fin.append_left, Function.comp_def] using
        (continuous_apply i).comp_continuousOn ho
    · intro i
      simpa only [PacketTest.input, Fin.append_right, Function.comp_def] using
        Complex.continuous_exp.comp_continuousOn
          ((continuous_apply i).comp_continuousOn hf)
  have hinput : ContinuousAt T.input z :=
    hinputOn.continuousAt (hsourceOpen.mem_nhds hsource)
  intro a ha word direction
  have hscope := (sourceTaylorSeriesFormula_scope C sign band terms).2 a ha
  have opened : IsOpen (a.domain E) := by
    rcases hscope with ⟨l, rfl⟩ | ⟨l, α, _, rfl⟩
    · exact (T.geometry.room sign band).domain_open
    · exact E.backgroundRawDomain_open l sign ⟨band.castSucc, α⟩
  have htag : a.function.tag (V.atom_rep a ha) = (a.evaluation E).lift := by
    rcases hscope with ⟨l, rfl⟩ | ⟨l, α, _, rfl⟩
    · simpa only [PacketAtom.function, PacketAtom.evaluation] using
        (V.same_lift _ ha).trans (hlift.trans (E.background_lift sign band l).symm)
    · simpa only [PacketAtom.function, PacketAtom.evaluation] using
        (V.same_lift _ ha).trans (hlift.trans (E.backgroundRaw_lift l sign band α).symm)
  let r : RepresentativeAt a.function (a.evaluation E).lift (T.input z) :=
    ⟨V.atom_rep a ha, V.contains a ha hS, htag⟩
  have hambient :
      evaluatedAmbientSourceDefect T.input z (V.valuation a) word direction =
        evaluatedAmbientSourceDefect T.input z
          (a.function.value (V.atom_rep a ha)) word direction := by
    cases direction with
    | independent j =>
        simpa only [evaluatedAmbientSourceDefect] using
          (ambientSourceDefect_congr_of_eqOn (input := fun x => x) (x := T.input z)
            S.domain_open (V.atom_value a ha) hS continuousAt_id
            (Pi.single j Complex.I) (Pi.single j 1) word)
    | path =>
        simpa only [evaluatedAmbientSourceDefect] using
          (ambientSourceDefect_congr_of_eqOn S.domain_open (V.atom_value a ha) hS
            hinput Complex.I 1 word)
  calc
    evaluatedAmbientSourceDefect T.input z (V.valuation a) word direction =
        evaluatedAmbientSourceDefect T.input z
          (a.function.value (V.atom_rep a ha)) word direction := hambient
    _ = liftedDefect (a.evaluation E) word direction z :=
      (liftedDefect_at_representative (a.evaluation E)
        opened Set.Subset.rfl (hdomains a ha) hinput r word direction).symm

end Hilbert16.ExponentialMonomial
