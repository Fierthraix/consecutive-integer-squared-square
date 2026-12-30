/- Modified 29 December 2026 for the consecutive-square interval construction.
Adapted from Nao Morikawa, PSR-68. See NOTICE and UPSTREAM-LICENSE. -/
import Nine
import Conclusion

namespace PSR.Example

/-- What remains to specialize the construction. The hypotheses give
integer cut data and capacity bounds. The conclusion uses a single placement
on every ordered coordinate line, including closed outer edges and corners. -/
theorem rectangle_of_data (grids : Nine.GridData) (plans : GlobalData) :
    IntervalGoal n w h :=
  conditional_rectangle (Nine.local_data grids) plans

#print axioms rectangle_of_data
end PSR.Example
