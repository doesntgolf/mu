; A bind's pattern must be exhaustive
with result do let #a <- the [#ok [#a, #b], #none] #ok #a in pure #yes
