import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.RawTaylorSupport
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestTerminalGerms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Terminal coefficients of the fixed finite implicit formulas -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {start : Fin (m+1)}

/-- At the last owning depth a sample of the actual finite raw formula
reads precisely the stored terminal coefficient of its later tail. -/
theorem LaterTailAtlas.terminal_of_fixed (V : LaterTailAtlas Tag F n b start)
    (last : start = Fin.last m) (sign : Bool) {f : LiftedFunction Tag (n+k)}
    (included : LocalLiftedInclusion f (V.raw sign ⟨start,0⟩))
    {lift : Tag} {x : ComplexSpace (n+k)} (r : RepresentativeAt f lift x)
    (ordinary : (fun j => x (Fin.castAdd k j)) ∈ (V.coefficient sign 0).domain) :
    r.value = (V.coefficient sign 0).value (fun j => x (Fin.castAdd k j)) := by
  subst start
  obtain ⟨rep,eq,_⟩ := included.sample r
  exact eq.trans (V.terminal_root_value sign rep.representative x rep.contains ordinary)

variable {Tag' : Type} {M N K : ℕ} {F' : FlagSignature M K} {c : Space N}
  {start' : Fin (M+1)}

/-- The selected old terminal tails are compared by their fixed formulas
on arbitrarily late ordinary slices. Representatives may be selected
separately at each point of the slice. -/
theorem LaterTailAtlas.terminal_compare_fixed
    (U : LaterTailAtlas Tag F n b start) (V : LaterTailAtlas Tag' F' N c start')
    (oldLast : start = Fin.last m) (newLast : start' = Fin.last M) (sign : Bool)
    {f : LiftedFunction Tag (n+k)} {g : LiftedFunction Tag' (N+K)}
    (intoU : LocalLiftedInclusion f (U.raw sign ⟨start,0⟩))
    (intoV : LocalLiftedInclusion g (V.raw sign ⟨start',0⟩))
    (π : Space N →L[ℝ] Space n) (base : π c = b)
    (z : ℕ → Space N) (tends : Tendsto z atTop (𝓝 c))
    (matched : ∃ᶠ a in atTop, ∀ᶠ t in 𝓝 (z a),
      ∃ (l : Tag) (l' : Tag') (x : ComplexSpace (n+k)) (y : ComplexSpace (N+K))
        (r : RepresentativeAt f l x) (r' : RepresentativeAt g l' y),
        (∀ j, x (Fin.castAdd k j) = (π t j : ℂ)) ∧
        (∀ j, y (Fin.castAdd K j) = (t j : ℂ)) ∧ r'.value = r.value) :
    (V.tree.array sign).coeff 0 = ComplexOrdinaryGerm.pullback π (π.analyticAt c) base
      ((U.tree.array sign).coeff 0) := by
  let old := U.coefficient sign (0 : Space m)
  let new := V.coefficient sign (0 : Space M)
  rw [← exponentOfCoordinates_zero M,← exponentOfCoordinates_zero m]
  apply old.pullback_of_local new π base z tends
  let oldOrd (t : Space N) : ComplexSpace n := fun j => (π t j : ℂ)
  let newOrd (t : Space N) : ComplexSpace N := fun j => (t j : ℂ)
  have oldContinuous : Continuous oldOrd := by
    apply continuous_pi
    intro j
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp π.continuous)
  have newContinuous : Continuous newOrd := by
    apply continuous_pi
    intro j
    exact Complex.continuous_ofReal.comp (continuous_apply j)
  have oldOpen : IsOpen (oldOrd ⁻¹' old.domain) := old.domain_open.preimage oldContinuous
  have newOpen : IsOpen (newOrd ⁻¹' new.domain) := new.domain_open.preimage newContinuous
  have oldBase : c ∈ oldOrd ⁻¹' old.domain := by
    change (fun j => (π c j : ℂ)) ∈ old.domain
    rw [base]
    exact old.contains_germ
  have newBase : c ∈ newOrd ⁻¹' new.domain := new.contains_germ
  refine (matched.and_eventually (tends.eventually ((oldOpen.inter newOpen).mem_nhds ⟨oldBase,newBase⟩))).mono ?_
  intro a ha
  obtain ⟨read,ho,hn⟩ := ha
  filter_upwards [read,oldOpen.mem_nhds ho,newOpen.mem_nhds hn] with t same hU hV
  obtain ⟨l,l',x,y,r,r',ox,oy,value⟩ := same
  have eqU := funext ox
  have eqV := funext oy
  have u := U.terminal_of_fixed oldLast sign intoU r (by rwa [eqU])
  have v := V.terminal_of_fixed newLast sign intoV r' (by rwa [eqV])
  rw [eqU] at u
  rw [eqV] at v
  exact v.symm.trans (value.trans u)

#print axioms LaterTailAtlas.terminal_of_fixed
#print axioms LaterTailAtlas.terminal_compare_fixed

end Hilbert16.Blueprint
