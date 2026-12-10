import GoodLiftStatements
import New.OneLift.LiftVolumeHeight

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open Polynomial Module LinearMap Submodule
open scoped Polynomial InnerProductSpace

namespace New.Data
variable {P : Parameters} {D : Data P}

theorem rpd_goodLift_inclusion_untwisted (j : D.LiftIndex) :
    (D.descentPair (1 : D.Twist) j).RpdKernelInclusion D.e₀
      (D.goodLift (1 : D.Twist) j).range := by
  intro w hw hS
  exact range_goodLift_le_range_inf_ker (D := D) (ϑ := (1 : D.Twist)) (j := j) hw hS

theorem rpd_goodLift_projection_untwisted (j : D.LiftIndex) :
    (D.descentPair (1 : D.Twist) j).RpdGoodProjectionStatement D.e₀
      (D.goodLift (1 : D.Twist) j).range :=
  (D.descentPair (1 : D.Twist) j).rpd_good_projection_of_inclusion D.e₀
    (D.goodLift (1 : D.Twist) j).range D.isCentralProj_e₀
    (rpd_goodLift_inclusion_untwisted j)

theorem rpd_goodLift_uniform_kernel_untwisted (j : D.LiftIndex) :
    (D.descentPair (1 : D.Twist) j).RpdGoodUniformStatement D.e₀
      (D.goodLift (1 : D.Twist) j).range :=
  (D.descentPair (1 : D.Twist) j).rpd_good_uniform_of_inclusion D.e₀
    (D.goodLift (1 : D.Twist) j).range D.isCentralProj_e₀
    (rpd_goodLift_inclusion_untwisted j)

#print axioms rpd_goodLift_inclusion_untwisted
#print axioms rpd_goodLift_projection_untwisted
#print axioms rpd_goodLift_uniform_kernel_untwisted

end New.Data

