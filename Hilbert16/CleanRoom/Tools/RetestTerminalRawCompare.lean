import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionCompare
import Hilbert16.CleanRoom.Tools.RetestTerminalEquationCompare
import Hilbert16.CleanRoom.Tools.RetestTerminalJetPullback
import Hilbert16.CleanRoom.Tools.RetestTerminalRawFormula
import Hilbert16.CleanRoom.Tools.RetestTerminalRawWeights
import Hilbert16.CleanRoom.Tools.RetestTerminalUnknownJets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Naturality of the full terminal raw Taylor coefficient -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
  {s : Fin (E.m+1)} {s' : Fin (D.m+1)}
  (U : LaterTailAtlas TU E.F (E.n+q) (Fin.append E.b u) s)
  (V : LaterTailAtlas TW D.F (D.n+q) (Fin.append D.b u) s')
  (j : Fin E.m) (oldLast : owningTailStart j = Fin.last E.m)
  (newLast : owningTailStart (p.node j) = Fin.last D.m) (sign : Bool)
  (tailsU : AmbientCoefficientTails SU) (tailsW : AmbientCoefficientTails SW)
  (requestU : PacketRequest E.m (E.n+q) E.k (Fin.append E.b u))
  (requestW : PacketRequest D.m (D.n+q) D.k (Fin.append D.b u))

local notation "center" => (fun l => ((Fin.append D.b u l : ℝ) : ℂ))
local notation "L" => p.independentComplexSelector

/-- The selected original raw child is the same holomorphic ordinary
germ in the retained independent chart. -/
theorem terminalRawFactor_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (arrays : p.IndependentArrays π base U.tree V.tree) (v : ℝ) :
    (terminalRawFactor V (p.node j) newLast sign v).value =ᶠ[𝓝 center]
      (terminalRawFactor U j oldLast sign v).value ∘ L := by
  apply OrdinaryCoefficient.complex_pullback_of_germ
    (terminalRawFactor U j oldLast sign v) (terminalRawFactor V (p.node j) newLast sign v)
    π base L (p.independentComplexSelector_real π select)
  have read := arrays.1 sign (exponentOfCoordinates E.m ((PacketLabel.child j 0 v).terminalExponent oldLast))
  rw [p.raiseTerminalExponent j oldLast newLast v] at read
  exact read

include oldLast newLast requestU requestW in
/-- The actual final correction factors compare on the full complex
ordinary neighborhood with all unknowns retained. -/
theorem terminalCorrectionFactor_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (v : ℝ) (i : Fin q) :
    (terminalCorrectionFactor (p.node j) sign tailsW v i).value =ᶠ[𝓝 center]
      (terminalCorrectionFactor j sign tailsU v i).value ∘ L := by
  apply OrdinaryCoefficient.complex_pullback_of_germ
    (terminalCorrectionFactor j sign tailsU v i) (terminalCorrectionFactor (p.node j) sign tailsW v i)
    π base L (p.independentComplexSelector_real π select)
  simpa only [exponentOfCoordinates_zero] using p.terminalCorrection_compare π base select eqs sign j oldLast newLast v i
    (tailsU j v i) (tailsW (p.node j) v i) requestU requestW

include requestU requestW in
/-- Every finite collision weight is retained as an ordinary germ. This
includes the original derivative and each actual correction coefficient. -/
theorem terminalRawWeight_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (arrays : p.IndependentArrays π base U.tree V.tree)
    (c : Retest.FlagExponent 1 × List (Retest.FlagExponent 1)) :
    terminalRawWeight V (p.node j) newLast sign tailsW c =ᶠ[𝓝 center]
      terminalRawWeight U j oldLast sign tailsU c ∘ L := by
  let X := terminalRawFactor U j oldLast sign (ofLex c.1).1
  let Y := terminalRawFactor V (p.node j) newLast sign (ofLex c.1).1
  have atBase : L center = fun l => ((Fin.append E.b u l : ℝ) : ℂ) := by
    rw [p.independentComplexSelector_real π select,base]
  have jets := eventually_all.mpr (fun color : Fin c.2.length → Fin q => terminalUnknownJet_pullback
    L (fun t => t ∘ p.ordinary) p.independentComplexSelector_append
    (by rw [atBase]; exact X.analytic _ X.contains_germ)
    (Y.analytic _ Y.contains_germ)
    (p.terminalRawFactor_compare π base U V j oldLast newLast sign select arrays (ofLex c.1).1) (List.ofFn color))
  have corrections := eventually_all.mpr (fun t : Fin c.2.length => eventually_all.mpr (fun i : Fin q =>
    p.terminalCorrectionFactor_compare π base j oldLast newLast sign tailsU tailsW requestU requestW select eqs
      (ofLex (c.2.get t)).1 i))
  filter_upwards [jets,corrections] with z hj hc
  change terminalRawWeight V (p.node j) newLast sign tailsW c z = terminalRawWeight U j oldLast sign tailsU c (L z)
  unfold terminalRawWeight
  apply Finset.sum_congr rfl
  intro color _
  have jet := hj color
  change terminalUnknownJet (List.ofFn color) Y.value z = terminalUnknownJet (List.ofFn color) X.value (L z) at jet
  rw [show (terminalRawFactor V (p.node j) newLast sign (ofLex c.1).1).value = Y.value from rfl,jet]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  exact hc t (color t)

include requestU requestW in
/-- Entire finite raw Taylor sums compare on the same independent
ordinary room. Unmatched syntactic collisions have zero actual weights. -/
theorem terminalRawFormula_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (arrays : p.IndependentArrays π base U.tree V.tree) (a : ℝ) :
    terminalRawFormula V (p.node j) newLast a sign tailsW =ᶠ[𝓝 center]
      terminalRawFormula U j oldLast a sign tailsU ∘ L := by
  let X := rawOwningTaylorFiber U.tree (fullOwningSeeds PU sign j) sign j 0 a
  let Y := rawOwningTaylorFiber V.tree (fullOwningSeeds PW sign (p.node j)) sign (p.node j) 0 a
  let w (c : Retest.FlagExponent 1 × List (Retest.FlagExponent 1)) :=
    (terminalRawWeight V (p.node j) newLast sign tailsW c : Germ (𝓝 center) ℂ)
  let v (c : Retest.FlagExponent 1 × List (Retest.FlagExponent 1)) :=
    ((terminalRawWeight U j oldLast sign tailsU c ∘ L) : Germ (𝓝 center) ℂ)
  have atBase : L center = fun l => ((Fin.append E.b u l : ℝ) : ℂ) := by
    rw [p.independentComplexSelector_real π select,base]
  have tend : Tendsto L (𝓝 center) (𝓝 (fun l => ((Fin.append E.b u l : ℝ) : ℂ))) := by
    rw [← atBase]
    exact p.independentComplexSelector.continuous.continuousAt
  have newZero (c) (old : c ∈ X) (fresh : c ∉ Y) : w c = 0 := by
    have read := (mem_rawOwningTaylorFiber U.tree (fullOwningSeeds PU sign j) sign j 0 a c).mp old
    have absent : (ofLex c.1).1 ∉ V.tree.children sign (p.node j) 0 ∨
        ∃ g ∈ c.2, g ∉ implicitPositiveClosure (fullOwningSeeds PW sign (p.node j)) := by
      by_contra! h
      exact fresh ((mem_rawOwningTaylorFiber V.tree (fullOwningSeeds PW sign (p.node j)) sign (p.node j) 0 a c).mpr
        ⟨h.1,h.2,read.2.2⟩)
    exact Germ.coe_eq.mpr (terminalRawWeight_zeroNear V (p.node j) newLast sign tailsW c requestW absent)
  have oldZero (c) (new : c ∈ Y) (fresh : c ∉ X) : v c = 0 := by
    have read := (mem_rawOwningTaylorFiber V.tree (fullOwningSeeds PW sign (p.node j)) sign (p.node j) 0 a c).mp new
    have absent : (ofLex c.1).1 ∉ U.tree.children sign j 0 ∨
        ∃ g ∈ c.2, g ∉ implicitPositiveClosure (fullOwningSeeds PU sign j) := by
      by_contra! h
      exact fresh ((mem_rawOwningTaylorFiber U.tree (fullOwningSeeds PU sign j) sign j 0 a c).mpr
        ⟨h.1,h.2,read.2.2⟩)
    exact Germ.coe_eq.mpr ((terminalRawWeight_zeroNear U j oldLast sign tailsU c requestU absent).comp_tendsto tend)
  have compare (c) : w c = v c := Germ.coe_eq.mpr (p.terminalRawWeight_compare π base U V j oldLast newLast sign
    tailsU tailsW requestU requestW select eqs arrays c)
  have sumV : (terminalRawFormula V (p.node j) newLast a sign tailsW : Germ (𝓝 center) ℂ) = ∑ c ∈ Y, w c := by
    change (Germ.coeRingHom (𝓝 center)) _ = ∑ c ∈ Y, (Germ.coeRingHom (𝓝 center)) _
    rw [← map_sum]
    congr 1
    funext z
    simp only [Finset.sum_apply]
    exact terminalRawFormula_sum V (p.node j) newLast sign tailsW a z
  have sumU : ((terminalRawFormula U j oldLast a sign tailsU ∘ L) : Germ (𝓝 center) ℂ) = ∑ c ∈ X, v c := by
    change (Germ.coeRingHom (𝓝 center)) _ = ∑ c ∈ X, (Germ.coeRingHom (𝓝 center)) _
    rw [← map_sum]
    congr 1
    funext z
    simp only [Finset.sum_apply]
    exact terminalRawFormula_sum U j oldLast sign tailsU a (L z)
  apply Germ.coe_eq.mp
  rw [sumV,sumU]
  calc
    _ = ∑ c ∈ X ∪ Y, w c := Finset.sum_subset Finset.subset_union_right (by
      intro c hc hn
      exact newZero c ((Finset.mem_union.mp hc).resolve_right hn) hn)
    _ = ∑ c ∈ X ∪ Y, v c := Finset.sum_congr rfl (fun c _ => compare c)
    _ = _ := (Finset.sum_subset Finset.subset_union_left (by
      intro c hc hn
      exact oldZero c ((Finset.mem_union.mp hc).resolve_left hn) hn)).symm

#print axioms terminalRawWeight_compare
#print axioms terminalRawFormula_compare

end Hilbert16.CleanRoom.Retention
