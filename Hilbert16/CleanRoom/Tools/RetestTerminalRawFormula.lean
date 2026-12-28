import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.JointUnknownJets
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.LiftedRawTaylorCoefficients
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails.RawTaylorCoefficientTail
import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestImplicitTerminalValues
import Hilbert16.CleanRoom.Tools.RetestTerminalFormulaLaw
import Hilbert16.CleanRoom.Tools.RetestTerminalIdentityTaylor
import Hilbert16.CleanRoom.Tools.RetestTerminalUnknownJets
import Hilbert16.CleanRoom.Tools.RetestTerminalZeroTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The complete ordinary formula for a final raw Taylor extraction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {s : Fin (m+1)} (U : LaterTailAtlas Tag F (n+q) (Fin.append b u) s)
  (j : Fin m) (last : owningTailStart j = Fin.last m) (a : ℝ) (sign : Bool)
  (tails : AmbientCoefficientTails S)

/-- The stored terminal coefficient of an original raw factor at the
first unextracted owning band. -/
def terminalRawFactor (v : ℝ) := U.coefficient sign ((PacketLabel.child j 0 v).terminalExponent last)

/-- The stored independent ordinary germ of one implicit correction
factor on the final owning band. -/
def terminalCorrectionFactor (v : ℝ) (i : Fin q) := (tails j v i).atlas.coefficient sign 0

/-- The complete finite collision formula with its original terminal
raw derivatives and actual independent correction germs. -/
def terminalRawFormula (z : ComplexSpace (n+q)) : ℂ :=
  ∑ p : OwningRawTaylorIndex P U.coefficientFamily sign j 0 a,
    ∑ color : Fin p.val.2.length → Fin q,
      ((1 / (p.val.2.length.factorial : ℂ)) * terminalUnknownJet (List.ofFn color)
        (terminalRawFactor U j last sign (ofLex p.val.1).1).value z) *
        ∏ t, (terminalCorrectionFactor j sign tails (ofLex (p.val.2.get t)).1 (color t)).value z

/-- Every factor of the terminal expression is holomorphic near the
ordinary base, hence so is the complete finite Taylor sum. -/
theorem terminalRawFormula_analytic : AnalyticAt ℂ (terminalRawFormula U j last a sign tails)
    (fun l => ((Fin.append b u l : ℝ) : ℂ)) := by
  unfold terminalRawFormula
  apply Finset.analyticAt_fun_sum
  intro p _
  apply Finset.analyticAt_fun_sum
  intro color _
  apply AnalyticAt.mul
  · apply analyticAt_const.mul
    exact terminalUnknownJet_analytic ((terminalRawFactor U j last sign (ofLex p.val.1).1).analytic _
      (terminalRawFactor U j last sign (ofLex p.val.1).1).contains_germ) (List.ofFn color)
  · apply Finset.analyticAt_fun_prod
    intro t _
    exact (terminalCorrectionFactor j sign tails (ofLex (p.val.2.get t)).1 (color t)).analytic _
      (terminalCorrectionFactor j sign tails (ofLex (p.val.2.get t)).1 (color t)).contains_germ

/-- The selected terminal correction tail evaluates its actual fixed
independent formula on a representative of that formula. -/
theorem AmbientCoefficientTail.fixed_terminal_value {i : Fin q} (K : AmbientCoefficientTail S j a i)
    (last : owningTailStart j = Fin.last m)
    {lift : Tag} {x : ComplexSpace ((n+q)+k)}
    (r : RepresentativeAt (liftedOwningCoefficient P sign j a i) lift x)
    (ordinary : (fun l => x (Fin.castAdd k l)) ∈ (K.atlas.coefficient sign 0).domain) :
    r.value = (K.atlas.coefficient sign 0).value (fun l => x (Fin.castAdd k l)) :=
  K.atlas.terminal_of_fixed last sign (K.fromFixed sign) r ordinary

/-- The complete actual final raw Taylor coefficient is the ordinary
germ of its finite explicit sum. The original correction function
factors read the independently constructed ambient terminal tails. -/
theorem RawTaylorCoefficientTail.terminal_formula_full (K : RawTaylorCoefficientTail S U j 0 a)
    (startEq : s = j.castSucc) (request : PacketRequest m (n+q) k (Fin.append b u)) :
    ((K.atlas.tree.array sign).coeff 0).val =
      ((fun t : Space (n+q) => terminalRawFormula U j last a sign tails (fun l => (t l : ℂ))) : Germ (𝓝 (Fin.append b u)) ℂ) := by
  apply K.data.terminal_formula S.contextData request last j rfl sign
    (terminalRawFormula U j last a sign tails) (terminalRawFormula_analytic U j last a sign tails)
  let I := OwningRawTaylorIndex P U.coefficientFamily sign j 0 a
  have nearSource (p : I) : ∀ᶠ t in 𝓝 (fun l => ((Fin.append b u l : ℝ) : ℂ)),
      t ∈ (terminalRawFactor U j last sign (ofLex p.val.1).1).domain :=
    (terminalRawFactor U j last sign (ofLex p.val.1).1).domain_open.mem_nhds
      (terminalRawFactor U j last sign (ofLex p.val.1).1).contains_germ
  have nearCorrection (p : I) (t : Fin p.val.2.length) (i : Fin q) :
      ∀ᶠ z in 𝓝 (fun l => ((Fin.append b u l : ℝ) : ℂ)),
        z ∈ (terminalCorrectionFactor j sign tails (ofLex (p.val.2.get t)).1 i).domain :=
    (terminalCorrectionFactor j sign tails (ofLex (p.val.2.get t)).1 i).domain_open.mem_nhds
      (terminalCorrectionFactor j sign tails (ofLex (p.val.2.get t)).1 i).contains_germ
  have allSource := eventually_all.mpr nearSource
  have allCorrection := eventually_all.mpr (fun p : I => eventually_all.mpr (fun t : Fin p.val.2.length =>
    eventually_all.mpr (nearCorrection p t)))
  filter_upwards [allSource,allCorrection] with t sources corrections r x hx proj
  let rep : RepresentativeAt (K.atlas.raw sign ⟨owningTailStart j,0⟩)
      ((K.atlas.raw sign ⟨owningTailStart j,0⟩).tag r) x := ⟨r,hx,rfl⟩
  obtain ⟨fixed,read,_⟩ := (K.toFixed sign).sample rep
  rw [show (K.atlas.raw sign ⟨owningTailStart j,0⟩).value r x = fixed.value from read]
  change fixed.representative.value x = terminalRawFormula U j last a sign tails t
  unfold OwningRawTaylorRepresentative.value terminalRawFormula
  apply Finset.sum_congr rfl
  intro p _
  unfold OwningRawTaylorRepresentative.weight
  apply Finset.sum_congr rfl
  intro color _
  have rawDomain := ((fixed.representative.mem_domain x).mp fixed.contains p).1
  let α := PacketLabel.child j 0 (ofLex p.val.1).1
  let ν := α.terminalExponent last
  have leafEq : PacketLabel.leaf m ν = α := α.leaf_terminalExponent last
  have rawRead := U.terminal_unknownJet sign ν
  rw [leafEq] at rawRead
  have rawJet := rawRead (zeroPrefix_child_later startEq _) (fixed.representative.raw p) x rawDomain
    (proj.symm ▸ sources p) (List.ofFn color)
  rw [proj] at rawJet
  have jet : originalUnknownJet (U.coefficientFamily.raw sign (PacketLabel.child j 0 (ofLex p.val.1).1))
      (fixed.representative.raw p) (List.ofFn color) x =
      terminalUnknownJet (List.ofFn color) (terminalRawFactor U j last sign (ofLex p.val.1).1).value t := rawJet
  rw [jet]
  congr 1
  apply Finset.prod_congr rfl
  intro t₀ _
  let c := color t₀
  let g := (ofLex (p.val.2.get t₀)).1
  let R := fixed.representative.increment p t₀ c
  have incrementDomain := ((fixed.representative.mem_domain x).mp fixed.contains p).2 t₀ c
  let sample : RepresentativeAt (liftedOwningCoefficient P sign j g c)
      ((liftedOwningCoefficient P sign j g c).tag R) x := ⟨R,incrementDomain,rfl⟩
  have ordinary : (fun l => x (Fin.castAdd k l)) ∈ ((tails j g c).atlas.coefficient sign 0).domain := by
    rw [proj]
    exact corrections p t₀ c
  have eq := AmbientCoefficientTail.fixed_terminal_value (j := j) (a := g) (sign := sign)
    (K := tails j g c) (last := last) (r := sample) ordinary
  rw [proj] at eq
  exact eq

#print axioms terminalRawFormula_analytic
#print axioms RawTaylorCoefficientTail.terminal_formula_full

end Hilbert16.Blueprint
