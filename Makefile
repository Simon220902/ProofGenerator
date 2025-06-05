# Default target
all: build

build:
	dotnet build -v m src

run:
	dotnet run --project src

test:
	dotnet test

testreport:
	-rm -rf UNITtests/TestResults/*
	dotnet test --collect:"XPlat Code Coverage"
	reportgenerator \
		-reports:"**/coverage.cobertura.xml" \
		-targetdir:"coverage-report" \
		-reporttypes:Html \

clean:
	dotnet clean
