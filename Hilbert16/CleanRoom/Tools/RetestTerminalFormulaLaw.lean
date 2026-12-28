import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedRawTaylorCoefficients
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails.RawTaylorCoefficientTail
import Hilbert16.Blueprint.FlagCalculus.RawTaylorSupport
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestImplicitTerminal
import Hilbert16.CleanRoom.Tools.RetestTailRootCoverage
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The terminal germ of an actual finite raw coefficient formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Metric
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {start : Fin (m+1)} {V : LaterTailAtlas Tag F n b start}

/-- At the last depth the actual fixed formula determines the entire
terminal coefficient germ. The original data provide the cofinal raw
representative needed for analytic uniqueness on the ordinary room. -/
theorem LaterTailData.terminal_formula (D : LaterTailData C V) (old : PacketData C)
    (request : PacketRequest m n k b) (last : start = Fin.last m)
    (j : Fin m) (own : j.val+1 = start.val) (sign : Bool)
    (f : ComplexSpace n → ℂ) (analytic : AnalyticAt ℂ f (fun l => (b l : ℂ)))
    (formula : ∀ᶠ t in 𝓝 (fun l => (b l : ℂ)),
      ∀ (r : (V.raw sign ⟨start,0⟩).Representative) (x : ComplexSpace (n+k)),
        x ∈ (V.raw sign ⟨start,0⟩).domain r →
        (fun l => x (Fin.castAdd k l)) = t → (V.raw sign ⟨start,0⟩).value r x = f t) :
    ((V.tree.array sign).coeff 0).val =
      ((fun t : Space n => f (fun l => (t l : ℂ))) : Germ (𝓝 b) ℂ) := by
  subst start
  let v := V.coefficient sign (0 : Space m)
  let center : ComplexSpace n := fun l => (b l : ℂ)
  have nearDomain : ∀ᶠ t in 𝓝 center, t ∈ v.domain := v.domain_open.mem_nhds v.contains_germ
  obtain ⟨r,hr,room⟩ := Metric.mem_nhds_iff.mp
    (nearDomain.and (analytic.eventually_analyticAt.and formula))
  have domain : ball center r ⊆ v.domain := fun _ h => (room h).1
  have fan : AnalyticOnNhd ℂ f (ball center r) := fun _ h => (room h).2.1
  obtain ⟨lift,x,hx,⟨rep⟩⟩ := D.root_near old request sign j own (ball center r) (ball_mem_nhds center hr)
  let t₀ : ComplexSpace n := fun l => x (Fin.castAdd k l)
  let slice (t : ComplexSpace n) : ComplexSpace (n+k) := Fin.append t (fun l => x (Fin.natAdd n l))
  have slice_eq : slice t₀ = x := by
    funext l
    induction l using Fin.addCases <;> simp [slice,t₀]
  have cont : Continuous slice := by
    apply continuous_pi
    intro l
    induction l using Fin.addCases with
    | left i => simpa [slice] using (continuous_apply i)
    | right i => simpa [slice] using (continuous_const : Continuous (fun _ : ComplexSpace n => x (Fin.natAdd n i)))
  have sliceRoom : ∀ᶠ t in 𝓝 t₀, slice t ∈ (V.raw sign ⟨Fin.last m,0⟩).domain rep.representative := by
    have opened := ((V.raw sign ⟨Fin.last m,0⟩).domain_open rep.representative).preimage cont
    apply opened.mem_nhds
    change slice t₀ ∈ (V.raw sign ⟨Fin.last m,0⟩).domain rep.representative
    rw [slice_eq]
    exact rep.contains
  have localEq : v.value =ᶠ[𝓝 t₀] f := by
    filter_upwards [sliceRoom,Metric.isOpen_ball.mem_nhds hx] with t hs ht
    have read := (room ht).2.2 rep.representative (slice t) hs (by funext l; simp [slice])
    have terminal := V.terminal_root_value sign rep.representative (slice t) hs
    have ht' : (fun l => slice t (Fin.castAdd k l)) = t := by funext l; simp [slice]
    rw [ht'] at terminal
    exact (terminal (domain ht)).symm.trans read
  have all := (v.analytic.mono domain).eqOn_of_preconnected_of_eventuallyEq fan (convex_ball center r).isPreconnected hx localEq
  have eq : v.value =ᶠ[𝓝 center] f := eventuallyEq_of_mem (ball_mem_nhds center hr) all
  have realContinuous : Continuous (fun t : Space n => fun l => (t l : ℂ)) :=
    continuous_pi fun l => Complex.continuous_ofReal.comp (continuous_apply l)
  have realEq := eq.comp_tendsto (realContinuous.continuousAt (x := b))
  rw [← exponentOfCoordinates_zero m,← v.coefficient_germ]
  exact Germ.coe_eq.mpr realEq

/-- A terminal raw Taylor coefficient outside its generated support has
zero full formal array in the actual independently constructed tail. -/
theorem RawTaylorCoefficientTail.terminal_absent {q : ℕ} {u : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
    {s : Fin (m+1)} {U : LaterTailAtlas Tag F (n+q) (Fin.append b u) s}
    {j : Fin m} {prefix₀ : Space j.val} {a : ℝ}
    (K : RawTaylorCoefficientTail S U j prefix₀ a) (last : owningTailStart j = Fin.last m)
    (request : PacketRequest m (n+q) k (Fin.append b u)) (sign : Bool)
    (absent : a ∉ rawOwningTaylorChildren U.tree (fullOwningSeeds P sign j) sign j prefix₀) :
    ∀ ν, (K.atlas.tree.array sign).coeff ν = 0 := by
  intro ν
  by_cases eq : ν = 0
  · subst ν
    apply Subtype.ext
    apply K.data.terminal_formula S.contextData request last j rfl sign (fun _ => 0) analyticAt_const
    filter_upwards with t r x hx _
    let rep : RepresentativeAt (K.atlas.raw sign ⟨owningTailStart j,0⟩)
        ((K.atlas.raw sign ⟨owningTailStart j,0⟩).tag r) x := ⟨r,hx,rfl⟩
    obtain ⟨fixed,read,_⟩ := (K.toFixed sign).sample rep
    exact read.trans (fixed.representative.absent absent x)
  · by_contra hn
    exact eq (K.atlas.terminal_support (congrArg Fin.val last) sign ν hn)

#print axioms LaterTailData.terminal_formula
#print axioms RawTaylorCoefficientTail.terminal_absent

end Hilbert16.Blueprint
