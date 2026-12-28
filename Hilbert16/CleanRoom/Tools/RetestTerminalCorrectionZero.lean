import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestOwningZeroTensors
import Hilbert16.CleanRoom.Tools.RetestTerminalZeroTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The unused last band of the original implicit system -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {sign : Bool} {j : Fin m}

/-- At the last owning band, the vanishing positive equation germs
force the actual finite independent correction functions to vanish on
all their representatives near the ordinary base. This includes
extraneous syntactic positive children of the old equation trees. -/
theorem liftedOwningCoefficient_zeroNear_terminalSeeds (last : owningTailStart j = Fin.last m)
    (a : ℝ) (i : Fin q)
    (zero : ∀ v ∈ fullOwningSeedValues P sign j, ∀ i,
      ((P.equation i).tree.array sign).coeff (exponentOfCoordinates m
        ((PacketLabel.child j 0 v).terminalExponent last)) = 0) :
    ∀ᶠ t in 𝓝 (fun l => ((Fin.append b u l : ℝ) : ℂ)),
      ∀ (R : OwningCoefficientWindow P sign j a) (z : ComplexSpace ((n+q)+k)),
        z ∈ (liftedOwningCoefficient P sign j a i).domain R →
        (fun l => z (Fin.castAdd k l)) = t → (liftedOwningCoefficient P sign j a i).value R z = 0 := by
  let S := (fullOwningSeedValues_left_finite P sign j a).toFinset
  have seed (r : ℝ) (hr : r ∈ S) : r ∈ fullOwningSeedValues P sign j := by
    have read : r ∈ fullOwningSeedValues P sign j ∩ Iic a := by simpa only [S,Set.Finite.mem_toFinset] using hr
    exact read.1
  have near (r : ℝ) (hr : r ∈ S) (l : Fin q) :=
    (P.equation l).toPacketAtlas.asLaterTail.raw_terminal_zeroNear sign (PacketLabel.child j 0 r) last
      ⟨Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim⟩ (zero r (seed r hr) l)
  have all := (eventually_all_finset S).mpr fun r hr => eventually_all.mpr (near r hr)
  obtain ⟨W,read,opened,base⟩ := mem_nhds_iff.mp all
  filter_upwards [opened.mem_nhds base] with t ht R z hz proj
  let y := (ordinaryGraphPair z).1
  let x := (ordinaryGraphPair z).2
  have inputEq : ordinaryGraphInput y x = z := ordinaryGraphInput_pair z
  have room : (y,x) ∈ R.room := hz
  change R.value i (y,x) = 0
  apply R.value_zero_of_seed_germs room _ i
  intro r hr small l
  have mem : r ∈ fullOwningSeedValues P sign j := (fullOwningSeeds_mem P sign j (owningExponent r)).mp hr
  have le : r ≤ a := Prod.Lex.monotone_fst _ _ small
  have hs : r ∈ S := by simpa only [S,Set.Finite.mem_toFinset] using (show r ∈ fullOwningSeedValues P sign j ∩ Iic a from ⟨mem,le⟩)
  let π (w : ComplexSpace q) : ComplexSpace (n+q) := fun j => ordinaryGraphInput y w (Fin.castAdd k j)
  have pairContinuous : Continuous (fun w : ComplexSpace q => (y,w)) := continuous_const.prodMk continuous_id
  have inputContinuous : Continuous (fun w : ComplexSpace q => ordinaryGraphInput y w) :=
    (ordinaryGraphEquiv n k q).continuous.comp pairContinuous
  have cont : Continuous π := continuous_pi fun l => (continuous_apply _).comp inputContinuous
  have atPoint : π x ∈ W := by
    change (fun l => ordinaryGraphInput y x (Fin.castAdd k l)) ∈ W
    rw [inputEq,proj]
    exact ht
  filter_upwards [(R.opened.preimage pairContinuous).mem_nhds room,(opened.preimage cont).mem_nhds atPoint] with w hw hW
  obtain ⟨rep,value⟩ := R.actual r (Or.inr ⟨mem,le⟩) (y,w) hw l
  exact value.trans (read hW r hs l rep.representative (ordinaryGraphInput y w) rep.contains rfl)

#print axioms liftedOwningCoefficient_zeroNear_terminalSeeds

end Hilbert16.Blueprint
