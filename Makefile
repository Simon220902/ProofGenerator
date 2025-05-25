# Default target
all: build

build:
	dotnet build src

run:
	dotnet run --project src

test:
	dotnet test

testreport:
	dotnet test --collect:"XPlat Code Coverage"
	reportgenerator \
		-reports:"**/coverage.cobertura.xml" \
		-targetdir:"coverage-report" \
		-reporttypes:Html \

clean:
	dotnet clean
